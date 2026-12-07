/-
# BSD Stage 3 — XField descent (five inputs; target `XField ≠ E3Field`)

Scope line: this module carries the XField descent of the NegElement part
report (pipe/negelement-e3/PART-REPORT.md §3): the five inputs
A / B / B′ / NORM-EVAL / M₁ whose assembly proves `XField ≠ E3Field`,
feeding the landed reduction `negElementE3_of_XField_ne`. One section per
input. This file is a pipe working module built against the landed tree;
it is not landed by this stage.

INPUT B (this section): `ψ₃` is irreducible over `K43`, where `ψ₃` is
descended to `K43[X]` as `psi3K43` — its map to `Kbar` is the tree's
`E143KbarCurve.Ψ₃` (`psi3K43_map_Kbar`).
-/

import Towers.BSD.BSD_Stage3_NegElement2

namespace Towers.BSD

open Polynomial

/-! ### Generic field helpers -/

/-- Over a field, a nonzero polynomial is a unit iff its `natDegree` is 0. -/
theorem isUnit_iff_natDegree_eq_zero_of_ne_zero {K : Type*} [Field K] {p : K[X]}
    (hp : p ≠ 0) : IsUnit p ↔ p.natDegree = 0 := by
  constructor
  · intro h
    obtain ⟨r, hr, hpr⟩ := Polynomial.isUnit_iff.mp h
    rw [← hpr]
    simp
  · intro h
    have hc0 : p.coeff 0 ≠ 0 := by
      intro hc
      apply hp
      simpa [hc] using eq_C_of_natDegree_eq_zero h
    rw [eq_C_of_natDegree_eq_zero h]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)

/-- A degree-one polynomial over a field has a root. -/
theorem exists_eval_eq_zero_of_natDegree_eq_one {K : Type*} [Field K] {p : K[X]}
    (h : p.natDegree = 1) : ∃ r : K, p.eval r = 0 := by
  have hp : p ≠ 0 := by
    intro hp0; rw [hp0] at h; simp at h
  have hc1 : p.coeff 1 ≠ 0 := by
    have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
    rwa [leadingCoeff, h] at hlc
  refine ⟨-p.coeff 0 / p.coeff 1, ?_⟩
  rw [eval_eq_sum_range, h]
  simp only [Finset.sum_range_succ]
  norm_num
  field_simp
  ring

/-! ### INPUT B — `ψ₃` irreducible over `K43` -/

/-- `ψ₃` over `ℚ`: `3X⁴ - 4X³ - 6X² - 21X + 6`. -/
noncomputable def psi3Q : ℚ[X] :=
  C 3 * X ^ 4 - C 4 * X ^ 3 - C 6 * X ^ 2 - C 21 * X + C 6

/-- `ψ₃` descended to `K43[X]` (coefficients in `ℚ ⊆ K43`). -/
noncomputable def psi3K43 : K43[X] := psi3Q.map (algebraMap ℚ K43)

theorem psi3Q_coeff_four : psi3Q.coeff 4 = 3 := by
  simp only [psi3Q, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  norm_num

theorem psi3Q_natDegree : psi3Q.natDegree = 4 := by
  have h : (C 3 * X ^ 4 - C 4 * X ^ 3 - C 6 * X ^ 2 - C 21 * X + C 6 : ℚ[X]).natDegree
      = 4 := by
    compute_degree!
  exact h

theorem psi3Q_ne_zero : psi3Q ≠ 0 := by
  intro h
  have h2 := psi3Q_natDegree
  rw [h] at h2
  simp at h2

theorem psi3K43_natDegree : psi3K43.natDegree = 4 := by
  rw [psi3K43, natDegree_map, psi3Q_natDegree]

theorem psi3K43_ne_zero : psi3K43 ≠ 0 := by
  intro h
  have h2 := psi3K43_natDegree
  rw [h] at h2
  simp at h2

/-- The descended `ψ₃` maps to the tree's `Ψ₃` over `Kbar`. -/
theorem psi3K43_map_Kbar :
    psi3K43.map (algebraMap K43 Kbar) = E143KbarCurve.Ψ₃ := by
  apply Polynomial.funext
  intro x
  have hmap : psi3K43.map (algebraMap K43 Kbar)
      = psi3Q.map (algebraMap ℚ Kbar) := by
    rw [psi3K43, Polynomial.map_map]
    congr 1
  rw [hmap, eval_map]
  rw [show psi3Q.eval₂ (algebraMap ℚ Kbar) x
      = 3 * x ^ 4 - 4 * x ^ 3 - 6 * x ^ 2 - 21 * x + 6 by
    simp [psi3Q, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]]
  exact (psi3_eval x).symm

/-! ### INPUT B, step 1: `ψ₃` is irreducible over `ℚ`.

Route: the monic integral model `mZ` (roots `3xᵢ`) is irreducible over `ℤ`
by reduction mod `5` (the pin's `Monic.irreducible_of_irreducible_map`),
then Gauss's lemma moves it to `ℚ`, and the linear substitution `X ↦ 3X`
moves it to `psi3Q`. -/

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The monic integral model `X⁴ - 4X³ - 18X² - 189X + 162` of `ψ₃`
(roots `3xᵢ` where `xᵢ` runs over the roots of `psi3Q`). -/
noncomputable def mZ : ℤ[X] :=
  X ^ 4 - C 4 * X ^ 3 - C 18 * X ^ 2 - C 189 * X + C 162

/-- `mZ` reduced mod `5`. -/
noncomputable def m5 : (ZMod 5)[X] := mZ.map (Int.castRingHom (ZMod 5))

theorem mZ_natDegree : mZ.natDegree = 4 := by
  have h : (X ^ 4 - C 4 * X ^ 3 - C 18 * X ^ 2 - C 189 * X + C 162 : ℤ[X]).natDegree
      = 4 := by
    compute_degree!
  exact h

theorem mZ_monic : mZ.Monic := by
  show mZ.coeff mZ.natDegree = 1
  rw [mZ_natDegree]
  simp only [mZ, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  norm_num

theorem m5_monic : m5.Monic := mZ_monic.map _

theorem m5_natDegree : m5.natDegree = 4 := by
  show (mZ.map _).natDegree = 4
  rw [mZ_monic.natDegree_map]
  exact mZ_natDegree

theorem m5_ne_zero : m5 ≠ 0 := by
  intro h
  have h2 := m5_natDegree
  rw [h] at h2
  simp at h2

theorem m5_eval : ∀ x : ZMod 5, m5.eval x
    = x^4 - 4*x^3 - 18*x^2 - 189*x + 162 := by
  intro x
  simp [m5, mZ]

theorem m5_no_root : ∀ x : ZMod 5, x^4 + x^3 + 2*x^2 + x + 2 ≠ 0 := by decide

theorem m5_eval_red : ∀ x : ZMod 5, m5.eval x = x^4 + x^3 + 2*x^2 + x + 2 := by
  have h2 : ∀ x : ZMod 5, x^4 - 4*x^3 - 18*x^2 - 189*x + 162
      = x^4 + x^3 + 2*x^2 + x + 2 := by decide
  intro x
  rw [m5_eval x]
  exact h2 x

theorem mZ_coeff_three : mZ.coeff 3 = -4 := by
  simp only [mZ, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem mZ_coeff_two : mZ.coeff 2 = -18 := by
  simp only [mZ, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem mZ_coeff_one : mZ.coeff 1 = -189 := by
  simp only [mZ, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem mZ_coeff_zero : mZ.coeff 0 = 162 := by
  simp only [mZ, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem m5_coeff_three : m5.coeff 3 = 1 := by
  rw [m5, coeff_map, mZ_coeff_three]
  decide

theorem m5_coeff_two : m5.coeff 2 = 2 := by
  rw [m5, coeff_map, mZ_coeff_two]
  decide

theorem m5_coeff_one : m5.coeff 1 = 1 := by
  rw [m5, coeff_map, mZ_coeff_one]
  decide

theorem m5_coeff_zero : m5.coeff 0 = 2 := by
  rw [m5, coeff_map, mZ_coeff_zero]
  decide

/-- The `(2,2)`-factor coefficient system for `m5` has no solution in `ZMod 5`. -/
theorem m5_sys : ∀ a b c d : ZMod 5,
    ¬ (a + c = 1 ∧ b + d + a * c = 2 ∧ a * d + b * c = 1 ∧ b * d = 2) := by decide

theorem m5_irreducible : Irreducible m5 := by
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 : m5.natDegree = 0 :=
      (isUnit_iff_natDegree_eq_zero_of_ne_zero m5_ne_zero).mp hu
    rw [m5_natDegree] at h0
    exact absurd h0 (by norm_num)
  · intro g h hgh
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hgh
      exact m5_ne_zero hgh
    have hh0 : h ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hgh
      exact m5_ne_zero hgh
    have hd : g.natDegree + h.natDegree = 4 := by
      have h2 : m5.natDegree = (g * h).natDegree := congrArg natDegree hgh
      rw [natDegree_mul hg0 hh0, m5_natDegree] at h2
      exact h2.symm
    have hg_le : g.natDegree ≤ 4 := by omega
    interval_cases hgdeg : g.natDegree
    · exact Or.inl ((isUnit_iff_natDegree_eq_zero_of_ne_zero hg0).mpr hgdeg)
    · obtain ⟨r, hr⟩ := exists_eval_eq_zero_of_natDegree_eq_one hgdeg
      have h3 : m5.eval r = 0 := by
        rw [hgh, eval_mul, hr, zero_mul]
      exact absurd (m5_eval_red r ▸ h3) (m5_no_root r)
    · have hhdeg : h.natDegree = 2 := by omega
      have hgc : g.coeff 2 ≠ 0 := by
        have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
        rwa [leadingCoeff, hgdeg] at hlc
      have hhc : h.coeff 2 ≠ 0 := by
        have hlc : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hh0
        rwa [leadingCoeff, hhdeg] at hlc
      set g' : (ZMod 5)[X] := C (g.coeff 2)⁻¹ * g with hg'def
      set h' : (ZMod 5)[X] := C (g.coeff 2) * h with hh'def
      have hprod : g' * h' = m5 := by
        have e : g' * h' = (C (g.coeff 2)⁻¹ * C (g.coeff 2)) * (g * h) := by
          rw [hg'def, hh'def]; ring
        rw [e, ← C_mul, inv_mul_cancel₀ hgc, C_1, one_mul]
        exact hgh.symm
      have hg'c2 : g'.coeff 2 = 1 := by
        rw [hg'def, coeff_C_mul, inv_mul_cancel₀ hgc]
      have hh'c2ne : h'.coeff 2 ≠ 0 := by
        rw [hh'def, coeff_C_mul]
        exact mul_ne_zero hgc hhc
      have hg'nd : g'.natDegree = 2 := by
        apply le_antisymm
        · rw [hg'def]
          exact (natDegree_C_mul_le _ _).trans hgdeg.le
        · apply le_natDegree_of_ne_zero
          rw [hg'c2]; exact one_ne_zero
      have hh'nd : h'.natDegree = 2 := by
        apply le_antisymm
        · rw [hh'def]
          exact (natDegree_C_mul_le _ _).trans hhdeg.le
        · apply le_natDegree_of_ne_zero
          exact hh'c2ne
      have hh'c2 : h'.coeff 2 = 1 := by
        have hlc : (g' * h').leadingCoeff = g'.leadingCoeff * h'.leadingCoeff :=
          leadingCoeff_mul g' h'
        rw [hprod] at hlc
        have hm5lc : m5.leadingCoeff = 1 := m5_monic
        have hg'lc : g'.leadingCoeff = 1 := by
          rw [leadingCoeff, hg'nd]; exact hg'c2
        rw [hm5lc, hg'lc, one_mul] at hlc
        rw [leadingCoeff, hh'nd] at hlc
        exact hlc.symm
      have hgrep : g' = X^2 + C (g'.coeff 1) * X + C (g'.coeff 0) := by
        have h1 : g' = ∑ i ∈ Finset.range (g'.natDegree + 1), C (g'.coeff i) * X ^ i :=
          as_sum_range_C_mul_X_pow g'
        rw [hg'nd] at h1
        conv_lhs => rw [h1, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_zero]
        simp only [zero_add, pow_zero, pow_one, mul_one]
        rw [hg'c2]
        simp only [C_1, one_mul]
        ring
      have hhrep : h' = X^2 + C (h'.coeff 1) * X + C (h'.coeff 0) := by
        have h1 : h' = ∑ i ∈ Finset.range (h'.natDegree + 1), C (h'.coeff i) * X ^ i :=
          as_sum_range_C_mul_X_pow h'
        rw [hh'nd] at h1
        conv_lhs => rw [h1, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_zero]
        simp only [zero_add, pow_zero, pow_one, mul_one]
        rw [hh'c2]
        simp only [C_1, one_mul]
        ring
      have hid : g' * h' = X^4 + C (g'.coeff 1 + h'.coeff 1) * X^3
          + C (g'.coeff 0 + h'.coeff 0 + g'.coeff 1 * h'.coeff 1) * X^2
          + C (g'.coeff 1 * h'.coeff 0 + g'.coeff 0 * h'.coeff 1) * X
          + C (g'.coeff 0 * h'.coeff 0) := by
        conv_lhs => rw [hgrep, hhrep]
        simp only [C_add, C_mul]
        ring
      have e3 : g'.coeff 1 + h'.coeff 1 = 1 := by
        have hc := congrArg (fun q : (ZMod 5)[X] => q.coeff 3) hprod
        rw [hid, m5_coeff_three] at hc
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
        norm_num at hc
        exact hc
      have e2 : g'.coeff 0 + h'.coeff 0 + g'.coeff 1 * h'.coeff 1 = 2 := by
        have hc := congrArg (fun q : (ZMod 5)[X] => q.coeff 2) hprod
        rw [hid, m5_coeff_two] at hc
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
        norm_num at hc
        exact hc
      have e1 : g'.coeff 1 * h'.coeff 0 + g'.coeff 0 * h'.coeff 1 = 1 := by
        have hc := congrArg (fun q : (ZMod 5)[X] => q.coeff 1) hprod
        rw [hid, m5_coeff_one] at hc
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
        norm_num at hc
        exact hc
      have e0 : g'.coeff 0 * h'.coeff 0 = 2 := by
        have hc := congrArg (fun q : (ZMod 5)[X] => q.coeff 0) hprod
        rw [hid, m5_coeff_zero] at hc
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
        norm_num at hc
        exact hc
      exact (m5_sys (g'.coeff 1) (g'.coeff 0) (h'.coeff 1) (h'.coeff 0)
        ⟨e3, e2, e1, e0⟩).elim
    · have hhdeg : h.natDegree = 1 := by omega
      obtain ⟨r, hr⟩ := exists_eval_eq_zero_of_natDegree_eq_one hhdeg
      have h3 : m5.eval r = 0 := by
        rw [hgh, eval_mul, hr, mul_zero]
      exact absurd (m5_eval_red r ▸ h3) (m5_no_root r)
    · have hhdeg : h.natDegree = 0 := by omega
      exact Or.inr ((isUnit_iff_natDegree_eq_zero_of_ne_zero hh0).mpr hhdeg)

theorem mZ_irreducible : Irreducible mZ :=
  Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 5)) mZ
    mZ_monic m5_irreducible

/-- The model `mZ` over `ℚ`. -/
noncomputable def modelQ : ℚ[X] :=
  X ^ 4 - 4 * X ^ 3 - 18 * X ^ 2 - 189 * X + 162

theorem modelQ_map : mZ.map (algebraMap ℤ ℚ) = modelQ := by
  simp [modelQ, mZ]

theorem modelQ_irreducible : Irreducible modelQ := by
  have h := (mZ_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    mZ_irreducible
  rwa [modelQ_map] at h

theorem modelQ_eval : ∀ x : ℚ, modelQ.eval x
    = x^4 - 4*x^3 - 18*x^2 - 189*x + 162 := by
  intro x
  simp [modelQ]

theorem psi3Q_eval : ∀ x : ℚ, psi3Q.eval x
    = 3 * x^4 - 4 * x^3 - 6 * x^2 - 21 * x + 6 := by
  intro x
  simp [psi3Q]

/-- Irreducibility is preserved under the linear substitution `X ↦ aX`
for `a ≠ 0`: `comp` with `C a * X` is an automorphism of `ℚ[X]`. -/
theorem irreducible_comp_linear {p : ℚ[X]} (hp : Irreducible p) (a : ℚ) (ha : a ≠ 0) :
    Irreducible (p.comp (C a * X)) := by
  have key : ∀ q : ℚ[X], (q.comp (C a * X)).comp (C a⁻¹ * X) = q := by
    intro q
    rw [comp_assoc]
    have hL : (C a * X).comp (C a⁻¹ * X) = X := by
      rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1,
        one_mul]
    rw [hL, comp_X]
  have key' : ∀ q : ℚ[X], (q.comp (C a⁻¹ * X)).comp (C a * X) = q := by
    intro q
    rw [comp_assoc]
    have hL : (C a⁻¹ * X).comp (C a * X) = X := by
      rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1,
        one_mul]
    rw [hL, comp_X]
  have back : ∀ {u : ℚ[X]}, IsUnit (u.comp (C a * X)) → IsUnit u := by
    intro u hu
    obtain ⟨b, hb1, hb2⟩ := isUnit_iff_exists.mp hu
    apply isUnit_iff_exists.mpr
    refine ⟨b.comp (C a⁻¹ * X), ?_, ?_⟩
    · have e : u * (b.comp (C a⁻¹ * X))
          = ((u.comp (C a * X)) * b).comp (C a⁻¹ * X) := by
        rw [mul_comp, key]
      rw [e, hb1, one_comp]
    · have e : (b.comp (C a⁻¹ * X)) * u
          = (b * (u.comp (C a * X))).comp (C a⁻¹ * X) := by
        rw [mul_comp, key]
      rw [e, hb2, one_comp]
  have fwd : ∀ {u : ℚ[X]}, IsUnit (u.comp (C a⁻¹ * X)) → IsUnit u := by
    intro u hu
    obtain ⟨b, hb1, hb2⟩ := isUnit_iff_exists.mp hu
    apply isUnit_iff_exists.mpr
    refine ⟨b.comp (C a * X), ?_, ?_⟩
    · have e : u * (b.comp (C a * X))
          = ((u.comp (C a⁻¹ * X)) * b).comp (C a * X) := by
        rw [mul_comp, key']
      rw [e, hb1, one_comp]
    · have e : (b.comp (C a * X)) * u
          = (b * (u.comp (C a⁻¹ * X))).comp (C a * X) := by
        rw [mul_comp, key']
      rw [e, hb2, one_comp]
  refine ⟨fun hu => hp.not_isUnit (back hu), ?_⟩
  intro f g hfg
  have h2 : p = (f.comp (C a⁻¹ * X)) * (g.comp (C a⁻¹ * X)) := by
    have e := congrArg (fun q : ℚ[X] => q.comp (C a⁻¹ * X)) hfg
    rwa [key, mul_comp] at e
  rcases hp.isUnit_or_isUnit h2 with hu | hu
  · exact Or.inl (fwd hu)
  · exact Or.inr (fwd hu)

theorem modelQ_comp : modelQ.comp (C 3 * X) = C 27 * psi3Q := by
  apply Polynomial.funext
  intro x
  rw [eval_comp]
  simp only [eval_mul, eval_C, eval_X]
  rw [modelQ_eval, psi3Q_eval]
  ring

/-- **INPUT B over `ℚ`**: `ψ₃` is irreducible over `ℚ`. -/
theorem psi3Q_irreducible : Irreducible psi3Q := by
  have h1 : Irreducible (modelQ.comp (C 3 * X)) :=
    irreducible_comp_linear modelQ_irreducible 3 (by norm_num)
  rw [modelQ_comp] at h1
  have hunit : IsUnit (C (27 : ℚ)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
  rw [mul_comm] at h1
  exact (associated_mul_unit_left psi3Q (C (27 : ℚ)) hunit).irreducible h1

/-! ### INPUT B, step 2: coordinates and conjugation on `K43 = ℚ(α43)`. -/

theorem fK_natDegree : (X ^ 2 + C (43 : ℚ)).natDegree = 2 := by
  have h : (X ^ 2 + C (43 : ℚ) : ℚ[X]).natDegree = 2 := by
    compute_degree!
  exact h

theorem fK_monic : (X ^ 2 + C (43 : ℚ)).Monic := by
  show (X ^ 2 + C (43 : ℚ)).coeff (X ^ 2 + C (43 : ℚ)).natDegree = 1
  rw [fK_natDegree]
  simp [coeff_add, coeff_X_pow, coeff_C]

theorem fK_ne_one : (X ^ 2 + C (43 : ℚ)) ≠ 1 := by
  intro hh
  have h2 := fK_natDegree
  rw [hh] at h2
  simp at h2

theorem alg_inj : Function.Injective (algebraMap ℚ K43) :=
  (algebraMap ℚ K43).injective

theorem alpha43_ne_zero : α43 ≠ 0 := by
  intro h
  have h43 : (-43 : K43) = 0 := by
    have hsq := α43_sq
    rw [h] at hsq
    rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hsq
    exact hsq.symm
  have h2 : algebraMap ℚ K43 (-43 : ℚ) = algebraMap ℚ K43 0 := by
    have e : algebraMap ℚ K43 (-43 : ℚ) = (-43 : K43) := by simp
    rw [e, map_zero]
    exact h43
  have h3 := alg_inj h2
  norm_num at h3

/-- Every element of `K43` has coordinates in the basis `1, α43`. -/
theorem coords_exists (z : K43) :
    ∃ a b : ℚ, z = algebraMap ℚ K43 a + algebraMap ℚ K43 b * α43 := by
  obtain ⟨q₀, hq₀⟩ := AdjoinRoot.mk_surjective (g := X ^ 2 + C (43 : ℚ)) z
  have hmk₀ : AdjoinRoot.mk (X ^ 2 + C (43 : ℚ)) (q₀ %ₘ (X ^ 2 + C (43 : ℚ))) = z := by
    rw [← hq₀]
    exact AdjoinRoot.mk_eq_mk.mpr ⟨-(q₀ /ₘ (X ^ 2 + C (43 : ℚ))), by
      linear_combination (modByMonic_add_div q₀ (X ^ 2 + C (43 : ℚ)))⟩
  set q : ℚ[X] := q₀ %ₘ (X ^ 2 + C (43 : ℚ)) with hq_def
  have hqdeg : q.natDegree < 2 := by
    have h := natDegree_modByMonic_lt q₀ fK_monic fK_ne_one
    rw [fK_natDegree] at h
    rwa [hq_def]
  refine ⟨q.coeff 0, q.coeff 1, ?_⟩
  have hq_eq : q = C (q.coeff 0) + C (q.coeff 1) * X := by
    ext n
    by_cases hn0 : n = 0
    · subst hn0
      simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C]
    by_cases hn1 : n = 1
    · subst hn1
      simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C]
    · have h1 : q.coeff n = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      have hn1' : ¬ (1 = n) := fun hh => hn1 hh.symm
      rw [h1]
      simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C, hn0, hn1']
  rw [hq_eq] at hmk₀
  rw [← hmk₀, map_add, map_mul, AdjoinRoot.mk_C (q.coeff 0),
    AdjoinRoot.mk_C (q.coeff 1), AdjoinRoot.mk_X]
  rfl

/-- The coordinates of an element of `K43` are unique. -/
theorem coords_unique {a b : ℚ}
    (h : algebraMap ℚ K43 a + algebraMap ℚ K43 b * α43 = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · refine ⟨?_, hb⟩
    rw [hb] at h
    have h' : algebraMap ℚ K43 a = 0 := by simpa using h
    have h2 : algebraMap ℚ K43 a = algebraMap ℚ K43 0 := by
      rw [h', map_zero]
    exact alg_inj h2
  · exfalso
    have hb0 : algebraMap ℚ K43 b ≠ 0 := by
      intro hc
      apply hb
      have h2 : algebraMap ℚ K43 b = algebraMap ℚ K43 0 := by
        rwa [map_zero]
      exact alg_inj h2
    have hα : α43 = algebraMap ℚ K43 (-a / b) := by
      have h2 : α43 * algebraMap ℚ K43 b = -algebraMap ℚ K43 a := by
        linear_combination h
      have h3 : α43 = -algebraMap ℚ K43 a / algebraMap ℚ K43 b := by
        rw [eq_div_iff_mul_eq hb0]
        rw [h2]
      rw [h3]
      rw [map_div₀, map_neg]
    have hsq : algebraMap ℚ K43 ((-a / b) ^ 2) = algebraMap ℚ K43 (-43) := by
      rw [map_pow, ← hα, α43_sq]
      simp
    have h4 := alg_inj hsq
    have hge : (0 : ℚ) ≤ (-a / b) ^ 2 := sq_nonneg _
    rw [h4] at hge
    norm_num at hge

theorem conj43_eval :
    (X ^ 2 + C (43 : ℚ)).eval₂ (algebraMap ℚ K43) (-α43) = 0 := by
  have e : (X ^ 2 + C (43 : ℚ)).eval₂ (algebraMap ℚ K43) (-α43)
      = (-α43) ^ 2 + algebraMap ℚ K43 43 := by
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
  rw [e, neg_sq, α43_sq]
  have e2 : algebraMap ℚ K43 (43 : ℚ) = (43 : K43) := by simp
  rw [e2]
  exact neg_add_cancel _

/-- Conjugation on `K43`: `α43 ↦ -α43`. -/
noncomputable def conj43 : K43 →+* K43 :=
  AdjoinRoot.lift (algebraMap ℚ K43) (-α43) conj43_eval

theorem conj43_root : conj43 α43 = -α43 :=
  AdjoinRoot.lift_root conj43_eval

theorem conj43_alg (a : ℚ) : conj43 (algebraMap ℚ K43 a) = algebraMap ℚ K43 a :=
  AdjoinRoot.lift_of conj43_eval

theorem conj43_add_form (a b : ℚ) :
    conj43 (algebraMap ℚ K43 a + algebraMap ℚ K43 b * α43)
      = algebraMap ℚ K43 a - algebraMap ℚ K43 b * α43 := by
  rw [map_add, map_mul, conj43_alg a, conj43_alg b, conj43_root]
  ring

theorem conj43_sub_form (a b : ℚ) :
    conj43 (algebraMap ℚ K43 a - algebraMap ℚ K43 b * α43)
      = algebraMap ℚ K43 a + algebraMap ℚ K43 b * α43 := by
  rw [map_sub, map_mul, conj43_alg a, conj43_alg b, conj43_root]
  ring

theorem conj43_involutive (z : K43) : conj43 (conj43 z) = z := by
  obtain ⟨a, b, hz⟩ := coords_exists z
  rw [hz, conj43_add_form, conj43_sub_form]

/-- The fixed field of conjugation on `K43` is `ℚ`. -/
theorem conj43_fixed {z : K43} (h : conj43 z = z) :
    ∃ a : ℚ, z = algebraMap ℚ K43 a := by
  obtain ⟨a, b, hz⟩ := coords_exists z
  have hz2 : conj43 z = algebraMap ℚ K43 a - algebraMap ℚ K43 b * α43 := by
    rw [hz, conj43_add_form]
  have hdiff : (algebraMap ℚ K43 a + algebraMap ℚ K43 b * α43)
      - (algebraMap ℚ K43 a - algebraMap ℚ K43 b * α43) = 0 := by
    rw [← hz, ← hz2, h]
    exact sub_self _
  have hw : algebraMap ℚ K43 0 + algebraMap ℚ K43 (2 * b) * α43 = 0 := by
    have e : algebraMap ℚ K43 0 + algebraMap ℚ K43 (2 * b) * α43
        = (algebraMap ℚ K43 a + algebraMap ℚ K43 b * α43)
          - (algebraMap ℚ K43 a - algebraMap ℚ K43 b * α43) := by
      simp only [map_zero, zero_add, map_mul, map_ofNat]
      ring
    rw [e]
    exact hdiff
  obtain ⟨-, hb⟩ := coords_unique hw
  have hb0 : b = 0 := by
    rcases mul_eq_zero.mp hb with h2 | hb'
    · norm_num at h2
    · exact hb'
  exact ⟨a, by rw [hz, hb0]; simp⟩

/-- `ψ₃` over `K43` is fixed by coefficient conjugation. -/
theorem map_conj43_psi3K43 : psi3K43.map conj43 = psi3K43 := by
  rw [psi3K43, Polynomial.map_map]
  congr 1
  ext a
  simp [RingHom.comp_apply, conj43_alg]

theorem map_conj43_map_conj43 (p : K43[X]) : (p.map conj43).map conj43 = p := by
  rw [Polynomial.map_map]
  have hcomp : conj43.comp conj43 = RingHom.id K43 := by
    apply AdjoinRoot.ringHom_ext
    · ext a
      show conj43 (conj43 (algebraMap ℚ K43 a)) = algebraMap ℚ K43 a
      rw [conj43_alg, conj43_alg]
    · show (conj43.comp conj43) α43 = α43
      rw [RingHom.comp_apply, conj43_root, map_neg, conj43_root, neg_neg]
  rw [hcomp]
  exact Polynomial.map_id

/-! ### INPUT B, step 3: `ψ₃` is irreducible over `K43`. -/

theorem psi3Q_coeff_three : psi3Q.coeff 3 = -4 := by
  simp only [psi3Q, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  norm_num

theorem psi3Q_coeff_two : psi3Q.coeff 2 = -6 := by
  simp only [psi3Q, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  norm_num

theorem psi3Q_coeff_one : psi3Q.coeff 1 = -21 := by
  simp only [psi3Q, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  norm_num

theorem psi3Q_coeff_zero : psi3Q.coeff 0 = 6 := by
  simp only [psi3Q, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  norm_num

/-- The monic associate `ψ₃/3` over `ℚ`. -/
noncomputable def psi3m : ℚ[X] := C (3 : ℚ)⁻¹ * psi3Q

theorem psi3m_natDegree : psi3m.natDegree = 4 := by
  apply le_antisymm
  · calc psi3m.natDegree ≤ psi3Q.natDegree := natDegree_C_mul_le _ _
    _ = 4 := psi3Q_natDegree
  · apply le_natDegree_of_ne_zero
    rw [psi3m, coeff_C_mul, psi3Q_coeff_four]
    norm_num

theorem psi3m_monic : psi3m.Monic := by
  show psi3m.coeff psi3m.natDegree = 1
  rw [psi3m_natDegree, psi3m, coeff_C_mul, psi3Q_coeff_four]
  norm_num

theorem psi3m_irreducible : Irreducible psi3m := by
  have hunit : IsUnit (C (3 : ℚ)⁻¹) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
  rw [psi3m, mul_comm]
  exact ((associated_mul_unit_left psi3Q (C (3 : ℚ)⁻¹) hunit).symm).irreducible
    psi3Q_irreducible

/-- The monic associate `ψ₃/3` over `K43`. -/
noncomputable def psi3mK : K43[X] := psi3m.map (algebraMap ℚ K43)

theorem psi3mK_coeff_three : psi3mK.coeff 3 = algebraMap ℚ K43 (-4 / 3) := by
  rw [psi3mK, coeff_map, psi3m, coeff_C_mul, psi3Q_coeff_three]
  congr 1
  norm_num

theorem psi3mK_coeff_two : psi3mK.coeff 2 = algebraMap ℚ K43 (-2) := by
  rw [psi3mK, coeff_map, psi3m, coeff_C_mul, psi3Q_coeff_two]
  congr 1
  norm_num

theorem psi3mK_coeff_one : psi3mK.coeff 1 = algebraMap ℚ K43 (-7) := by
  rw [psi3mK, coeff_map, psi3m, coeff_C_mul, psi3Q_coeff_one]
  congr 1
  norm_num

theorem psi3mK_coeff_zero : psi3mK.coeff 0 = algebraMap ℚ K43 2 := by
  rw [psi3mK, coeff_map, psi3m, coeff_C_mul, psi3Q_coeff_zero]
  congr 1
  norm_num

/-- A degree-`1` factor of `ψ₃` over `K43` would give a root whose minimal
polynomial over `ℚ` has degree `≤ [K43 : ℚ] = 2 < 4`, contradicting the
irreducibility of `ψ₃` over `ℚ`. -/
theorem psi3K43_no_linear_factor {u v : K43[X]} (hu : u.natDegree = 1)
    (h : psi3K43 = u * v) : False := by
  obtain ⟨r, hr⟩ := exists_eval_eq_zero_of_natDegree_eq_one hu
  have hroot : psi3K43.eval r = 0 := by
    rw [h, eval_mul, hr, zero_mul]
  have haeval : aeval r psi3Q = 0 := by
    have e : aeval r psi3Q = psi3K43.eval r := by
      rw [aeval_def, psi3K43, eval_map]
    rw [e]
    exact hroot
  have hint : IsIntegral ℚ r := IsIntegral.of_finite ℚ r
  have hdvd : minpoly ℚ r ∣ psi3Q := minpoly.dvd ℚ r haeval
  have hpos : 0 < (minpoly ℚ r).natDegree := minpoly.natDegree_pos hint
  have hle : (minpoly ℚ r).natDegree ≤ 2 := by
    have h2 : (minpoly ℚ r).natDegree ≤ Module.finrank ℚ K43 :=
      minpoly.natDegree_le r
    rwa [finrank_K43] at h2
  obtain ⟨w, hw⟩ := hdvd
  rcases psi3Q_irreducible.isUnit_or_isUnit hw with hunit | hunit
  · have h0 : (minpoly ℚ r).natDegree = 0 :=
      (isUnit_iff_natDegree_eq_zero_of_ne_zero (minpoly.ne_zero hint)).mp hunit
    omega
  · have hw0 : w ≠ 0 := by
      intro hc
      rw [hc, mul_zero] at hw
      exact psi3Q_ne_zero hw
    have hdeg : psi3Q.natDegree = (minpoly ℚ r).natDegree + w.natDegree := by
      rw [hw, natDegree_mul (minpoly.ne_zero hint) hw0]
    have hwdeg : w.natDegree = 0 :=
      (isUnit_iff_natDegree_eq_zero_of_ne_zero hw0).mp hunit
    rw [psi3Q_natDegree, hwdeg] at hdeg
    omega

/-- Norm descent: for a quadratic `u` over `K43` whose norm
`u · σu` has leading coefficient `algebraMap c` with `c ≠ 0` rational,
the norm descends to a quartic over `ℚ` with leading coefficient `c`. -/
theorem descend_norm {u : K43[X]} (hu_nd : u.natDegree = 2) {c : ℚ} (hc0 : c ≠ 0)
    (hc : algebraMap ℚ K43 c = (u * (u.map conj43)).coeff 4) :
    ∃ U : ℚ[X], U.natDegree = 4 ∧ U.coeff 4 = c ∧
      U.map (algebraMap ℚ K43) = u * (u.map conj43) := by
  have hu0 : u ≠ 0 := by
    intro hc'
    rw [hc'] at hu_nd
    simp at hu_nd
  have hinj : Function.Injective conj43 :=
    Function.Involutive.injective conj43_involutive
  have hmap_nd : (u.map conj43).natDegree = 2 := by
    rw [natDegree_map_eq_of_injective hinj]
    exact hu_nd
  have hmap0 : u.map conj43 ≠ 0 := by
    intro hc'
    apply hu0
    exact (Polynomial.map_injective conj43 hinj) (a₁ := u) (a₂ := 0) (by rw [hc']; simp)
  set G : K43[X] := u * (u.map conj43) with hGdef
  have hGnd : G.natDegree = 4 := by
    rw [hGdef, natDegree_mul hu0 hmap0, hu_nd, hmap_nd]
  have hGfix : ∀ n, conj43 (G.coeff n) = G.coeff n := by
    intro n
    have h1 : (G.map conj43).coeff n = conj43 (G.coeff n) := coeff_map conj43 n
    have h2 : G.map conj43 = G := by
      rw [hGdef, Polynomial.map_mul, map_conj43_map_conj43, mul_comm]
    rw [h2] at h1
    exact h1.symm
  choose q hq using fun n => conj43_fixed (hGfix n)
  set U : ℚ[X] := ∑ i ∈ Finset.range 5, C (q i) * X ^ i with hUdef
  have hUcoeff_all : ∀ n, U.coeff n = if n < 5 then q n else 0 := by
    intro n
    have e : U.coeff n = ∑ i ∈ Finset.range 5, (C (q i) * X ^ i).coeff n := by
      have h := map_sum (Polynomial.lcoeff ℚ n) (fun i => C (q i) * X ^ i)
        (Finset.range 5)
      simp only [Polynomial.lcoeff_apply] at h
      rw [hUdef]
      exact h
    rw [e]
    by_cases hn : n < 5
    · rw [if_pos hn, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
      · simp [coeff_C_mul, coeff_X_pow_self]
      · intro i _ hi
        simp [coeff_C_mul, coeff_X_pow, show ¬ n = i from fun hh => hi hh.symm]
    · rw [if_neg hn]
      apply Finset.sum_eq_zero
      intro i hi
      have hii : i < 5 := Finset.mem_range.mp hi
      simp [coeff_C_mul, coeff_X_pow, show ¬ n = i by omega]
  have hUnd_le : U.natDegree ≤ 4 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hUcoeff_all m, if_neg (by omega : ¬ m < 5)]
  have hU4 : U.coeff 4 = q 4 := by
    rw [hUcoeff_all 4, if_pos (by norm_num : (4 : ℕ) < 5)]
  have hG4 : G.coeff 4 = algebraMap ℚ K43 c := hc.symm
  have hq4 : q 4 = c := alg_inj ((hq 4).symm.trans hG4)
  have hq4ne : q 4 ≠ 0 := by
    rw [hq4]
    exact hc0
  have hUnd : U.natDegree = 4 :=
    le_antisymm hUnd_le (le_natDegree_of_ne_zero (by rw [hU4]; exact hq4ne))
  refine ⟨U, hUnd, by rw [hU4, hq4], ?_⟩
  apply Polynomial.ext
  intro n
  rw [coeff_map]
  by_cases hn : n < 5
  · rw [hUcoeff_all n, if_pos hn]
    exact (hq n).symm
  · have h1 : U.coeff n = 0 := by
      rw [hUcoeff_all n, if_neg hn]
    have h2 : G.coeff n = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [hGnd]; omega)
    rw [h1, h2]
    simp

/-- The coefficient comparison: a monic quadratic over `K43` whose norm is
`ψ₃/3` would force a rational solution of the `(2,2)` system, which does
not exist (the cubic `72a₀³ + 72a₀² + 24a₀ − 617` has no root `≤ −11/9`). -/
theorem eq_psi3mK_of_monic_quad {u : K43[X]} (hu_nd : u.natDegree = 2)
    (hu_c2 : u.coeff 2 = 1) (h : u * (u.map conj43) = psi3mK) : False := by
  have hurep : u = X^2 + C (u.coeff 1) * X + C (u.coeff 0) := by
    have h1 : u = ∑ i ∈ Finset.range (u.natDegree + 1), C (u.coeff i) * X ^ i :=
      as_sum_range_C_mul_X_pow u
    rw [hu_nd] at h1
    conv_lhs => rw [h1, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [zero_add, pow_zero, pow_one, mul_one]
    rw [hu_c2]
    simp only [C_1, one_mul]
    ring
  have hσrep : u.map conj43
      = X^2 + C (conj43 (u.coeff 1)) * X + C (conj43 (u.coeff 0)) := by
    conv_lhs => rw [hurep]
    simp [map_add, map_mul, map_pow, map_C, map_X]
  have hid' : ∀ α β : K43, (X ^ 2 + C α * X + C β)
        * (X ^ 2 + C (conj43 α) * X + C (conj43 β))
      = X ^ 4 + C (α + conj43 α) * X ^ 3
        + C (β + conj43 β + α * conj43 α) * X ^ 2
        + C (α * conj43 β + conj43 α * β) * X + C (β * conj43 β) := by
    intro α β
    simp only [C_add, C_mul]
    ring
  have hid : u * (u.map conj43) = X^4 + C (u.coeff 1 + conj43 (u.coeff 1)) * X^3
      + C (u.coeff 0 + conj43 (u.coeff 0) + u.coeff 1 * conj43 (u.coeff 1)) * X^2
      + C (u.coeff 1 * conj43 (u.coeff 0) + conj43 (u.coeff 1) * u.coeff 0) * X
      + C (u.coeff 0 * conj43 (u.coeff 0)) := by
    have h := hid' (u.coeff 1) (u.coeff 0)
    rwa [← hurep, ← hσrep] at h
  have e3 : u.coeff 1 + conj43 (u.coeff 1) = algebraMap ℚ K43 (-4 / 3) := by
    have hc := congrArg (fun q : K43[X] => q.coeff 3) h
    rw [hid, psi3mK_coeff_three] at hc
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
    norm_num at hc
    rw [hc]
    norm_num
  have e2 : u.coeff 0 + conj43 (u.coeff 0) + u.coeff 1 * conj43 (u.coeff 1)
      = algebraMap ℚ K43 (-2) := by
    have hc := congrArg (fun q : K43[X] => q.coeff 2) h
    rw [hid, psi3mK_coeff_two] at hc
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
    norm_num at hc
    rw [hc]
    norm_num
  have e1 : u.coeff 1 * conj43 (u.coeff 0) + conj43 (u.coeff 1) * u.coeff 0
      = algebraMap ℚ K43 (-7) := by
    have hc := congrArg (fun q : K43[X] => q.coeff 1) h
    rw [hid, psi3mK_coeff_one] at hc
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
    norm_num at hc
    rw [hc]
    norm_num
  have e0 : u.coeff 0 * conj43 (u.coeff 0) = algebraMap ℚ K43 2 := by
    have hc := congrArg (fun q : K43[X] => q.coeff 0) h
    rw [hid, psi3mK_coeff_zero] at hc
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
    norm_num at hc
    rw [hc]
    norm_num
  obtain ⟨a₁, b₁, hαc⟩ := coords_exists (u.coeff 1)
  obtain ⟨a₀, b₀, hβc⟩ := coords_exists (u.coeff 0)
  have hσα : conj43 (u.coeff 1) = algebraMap ℚ K43 a₁ - algebraMap ℚ K43 b₁ * α43 := by
    rw [hαc]
    exact conj43_add_form a₁ b₁
  have hσβ : conj43 (u.coeff 0) = algebraMap ℚ K43 a₀ - algebraMap ℚ K43 b₀ * α43 := by
    rw [hβc]
    exact conj43_add_form a₀ b₀
  have hαsum : (algebraMap ℚ K43 a₁ + algebraMap ℚ K43 b₁ * α43)
      + (algebraMap ℚ K43 a₁ - algebraMap ℚ K43 b₁ * α43)
      = algebraMap ℚ K43 (2 * a₁) := by
    have e : algebraMap ℚ K43 (2 * a₁)
        = algebraMap ℚ K43 a₁ + algebraMap ℚ K43 a₁ := by
      rw [show (2 : ℚ) * a₁ = a₁ + a₁ from by ring, map_add]
    rw [e]
    ring
  have hβsum : (algebraMap ℚ K43 a₀ + algebraMap ℚ K43 b₀ * α43)
      + (algebraMap ℚ K43 a₀ - algebraMap ℚ K43 b₀ * α43)
      = algebraMap ℚ K43 (2 * a₀) := by
    have e : algebraMap ℚ K43 (2 * a₀)
        = algebraMap ℚ K43 a₀ + algebraMap ℚ K43 a₀ := by
      rw [show (2 : ℚ) * a₀ = a₀ + a₀ from by ring, map_add]
    rw [e]
    ring
  have hαprod : (algebraMap ℚ K43 a₁ + algebraMap ℚ K43 b₁ * α43)
      * (algebraMap ℚ K43 a₁ - algebraMap ℚ K43 b₁ * α43)
      = algebraMap ℚ K43 (a₁ ^ 2 + 43 * b₁ ^ 2) := by
    have e : algebraMap ℚ K43 (a₁ ^ 2 + 43 * b₁ ^ 2)
        = (algebraMap ℚ K43 a₁) ^ 2 + 43 * (algebraMap ℚ K43 b₁) ^ 2 := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
    rw [e]
    linear_combination -(algebraMap ℚ K43 b₁) ^ 2 * α43_sq
  have hβprod : (algebraMap ℚ K43 a₀ + algebraMap ℚ K43 b₀ * α43)
      * (algebraMap ℚ K43 a₀ - algebraMap ℚ K43 b₀ * α43)
      = algebraMap ℚ K43 (a₀ ^ 2 + 43 * b₀ ^ 2) := by
    have e : algebraMap ℚ K43 (a₀ ^ 2 + 43 * b₀ ^ 2)
        = (algebraMap ℚ K43 a₀) ^ 2 + 43 * (algebraMap ℚ K43 b₀) ^ 2 := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
    rw [e]
    linear_combination -(algebraMap ℚ K43 b₀) ^ 2 * α43_sq
  have hcross : (algebraMap ℚ K43 a₁ + algebraMap ℚ K43 b₁ * α43)
        * (algebraMap ℚ K43 a₀ - algebraMap ℚ K43 b₀ * α43)
      + (algebraMap ℚ K43 a₁ - algebraMap ℚ K43 b₁ * α43)
        * (algebraMap ℚ K43 a₀ + algebraMap ℚ K43 b₀ * α43)
      = algebraMap ℚ K43 (2 * (a₁ * a₀ + 43 * b₁ * b₀)) := by
    have e : algebraMap ℚ K43 (2 * (a₁ * a₀ + 43 * b₁ * b₀))
        = 2 * (algebraMap ℚ K43 a₁ * algebraMap ℚ K43 a₀
          + 43 * (algebraMap ℚ K43 b₁ * algebraMap ℚ K43 b₀)) := by
      simp only [map_add, map_mul, map_ofNat]
      ring
    rw [e]
    linear_combination (-2 * (algebraMap ℚ K43 b₁ * algebraMap ℚ K43 b₀)) * α43_sq
  have hE3 : 2 * a₁ = -4 / 3 := by
    have e : algebraMap ℚ K43 (2 * a₁) = algebraMap ℚ K43 (-4 / 3) := by
      rw [← hαsum, ← hαc, ← hσα]
      exact e3
    exact alg_inj e
  have hE0 : a₀ ^ 2 + 43 * b₀ ^ 2 = 2 := by
    have e : algebraMap ℚ K43 (a₀ ^ 2 + 43 * b₀ ^ 2) = algebraMap ℚ K43 2 := by
      rw [← hβprod, ← hβc, ← hσβ]
      exact e0
    exact alg_inj e
  have hE2 : 2 * a₀ + (a₁ ^ 2 + 43 * b₁ ^ 2) = -2 := by
    have e : algebraMap ℚ K43 (2 * a₀ + (a₁ ^ 2 + 43 * b₁ ^ 2))
        = algebraMap ℚ K43 (-2) := by
      rw [map_add, ← hβsum, ← hαprod, ← hβc, ← hσβ, ← hαc, ← hσα]
      exact e2
    exact alg_inj e
  have hE1 : 2 * (a₁ * a₀ + 43 * b₁ * b₀) = -7 := by
    have e : algebraMap ℚ K43 (2 * (a₁ * a₀ + 43 * b₁ * b₀))
        = algebraMap ℚ K43 (-7) := by
      rw [← hcross, ← hαc, ← hσβ, ← hσα, ← hβc]
      exact e1
    exact alg_inj e
  have ha₁ : a₁ = -2 / 3 := by linarith
  have h5 : 43 * b₁ ^ 2 = -22 / 9 - 2 * a₀ := by
    rw [ha₁] at hE2
    linarith
  have h6 : 43 * b₀ ^ 2 = 2 - a₀ ^ 2 := by linarith
  have h3' : 43 * b₁ * b₀ = (2 / 3) * a₀ - 7 / 2 := by
    rw [ha₁] at hE1
    linarith
  have h4 : ((2 / 3) * a₀ - 7 / 2) ^ 2 = (-22 / 9 - 2 * a₀) * (2 - a₀ ^ 2) := by
    have e1 : (43 * b₁ * b₀) ^ 2 = (43 * b₁ ^ 2) * (43 * b₀ ^ 2) := by ring
    rw [h3', h5, h6] at e1
    exact e1
  have cubic : 72 * a₀ ^ 3 + 72 * a₀ ^ 2 + 24 * a₀ - 617 = 0 := by
    linear_combination -36 * h4
  have ha0le : a₀ ≤ -11 / 9 := by
    have hnn : (0 : ℚ) ≤ 43 * b₁ ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg b₁)
    linarith
  have hprod : (0 : ℚ) ≤ -(a₀ + 11 / 9) * (72 * (a₀ - 1 / 9) ^ 2 + 384 / 9) := by
    apply mul_nonneg
    · linarith
    · have hsq := sq_nonneg (a₀ - 1 / 9)
      linarith
  have hfact : (a₀ + 11 / 9) * (72 * (a₀ - 1 / 9) ^ 2 + 384 / 9)
      = 72 * a₀ ^ 3 + 72 * a₀ ^ 2 + 24 * a₀ + 4312 / 81 := by
    ring
  nlinarith [cubic, hprod, hfact]

theorem map_conj43_psi3mK : psi3mK.map conj43 = psi3mK := by
  rw [psi3mK, Polynomial.map_map]
  congr 1
  ext z
  simp [conj43_alg]

/-- INPUT B: `ψ₃` is irreducible over `K43`. -/
theorem psi3K43_irreducible : Irreducible psi3K43 := by
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 : psi3K43.natDegree = 0 :=
      (isUnit_iff_natDegree_eq_zero_of_ne_zero psi3K43_ne_zero).mp hu
    rw [psi3K43_natDegree] at h0
    exact absurd h0 (by norm_num)
  · intro g h hgh
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hgh
      exact psi3K43_ne_zero hgh
    have hh0 : h ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hgh
      exact psi3K43_ne_zero hgh
    have hd : g.natDegree + h.natDegree = 4 := by
      have h2 : psi3K43.natDegree = (g * h).natDegree := congrArg natDegree hgh
      rw [natDegree_mul hg0 hh0, psi3K43_natDegree] at h2
      exact h2.symm
    have hg_le : g.natDegree ≤ 4 := by omega
    interval_cases hgdeg : g.natDegree
    · exact Or.inl ((isUnit_iff_natDegree_eq_zero_of_ne_zero hg0).mpr hgdeg)
    · exact (psi3K43_no_linear_factor hgdeg hgh).elim
    · have hhdeg : h.natDegree = 2 := by omega
      have hgc : g.coeff 2 ≠ 0 := by
        have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
        rwa [leadingCoeff, hgdeg] at hlc
      have hhc : h.coeff 2 ≠ 0 := by
        have hlc : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hh0
        rwa [leadingCoeff, hhdeg] at hlc
      have hcgch : g.coeff 2 * h.coeff 2 = algebraMap ℚ K43 3 := by
        have hnd4 : (g * h).natDegree = 4 := by
          rw [natDegree_mul hg0 hh0, hgdeg, hhdeg]
        have e2 : (g * h).coeff 4 = g.leadingCoeff * h.leadingCoeff := by
          have e : (g * h).coeff 4 = (g * h).leadingCoeff := by
            rw [leadingCoeff, hnd4]
          rw [e, leadingCoeff_mul]
        have e3 : (g * h).coeff 4 = algebraMap ℚ K43 3 := by
          rw [← hgh, psi3K43, coeff_map, psi3Q_coeff_four]
        rw [e3] at e2
        rw [leadingCoeff, hgdeg, leadingCoeff, hhdeg] at e2
        exact e2.symm
      set g₁ : K43[X] := C (g.coeff 2)⁻¹ * g with hg₁def
      set h₁ : K43[X] := C (g.coeff 2) * h with hh₁def
      have hprod : g₁ * h₁ = psi3K43 := by
        have e : g₁ * h₁ = (C (g.coeff 2)⁻¹ * C (g.coeff 2)) * (g * h) := by
          rw [hg₁def, hh₁def]; ring
        rw [e, ← C_mul, inv_mul_cancel₀ hgc, C_1, one_mul]
        exact hgh.symm
      have hg₁c2 : g₁.coeff 2 = 1 := by
        rw [hg₁def, coeff_C_mul, inv_mul_cancel₀ hgc]
      have hg₁nd : g₁.natDegree = 2 := by
        apply le_antisymm
        · rw [hg₁def]
          exact (natDegree_C_mul_le _ _).trans hgdeg.le
        · exact le_natDegree_of_ne_zero (by rw [hg₁c2]; exact one_ne_zero)
      have hh₁c2ne : h₁.coeff 2 ≠ 0 := by
        rw [hh₁def, coeff_C_mul]
        exact mul_ne_zero hgc hhc
      have hh₁nd : h₁.natDegree = 2 := by
        apply le_antisymm
        · rw [hh₁def]
          exact (natDegree_C_mul_le _ _).trans hhdeg.le
        · exact le_natDegree_of_ne_zero hh₁c2ne
      have hg₁0 : g₁ ≠ 0 := by
        intro hc
        rw [hc] at hg₁nd
        simp at hg₁nd
      have hh₁0 : h₁ ≠ 0 := by
        intro hc
        rw [hc] at hh₁nd
        simp at hh₁nd
      have hinj : Function.Injective conj43 :=
        Function.Involutive.injective conj43_involutive
      have hσg₁nd : (g₁.map conj43).natDegree = 2 := by
        rw [natDegree_map_eq_of_injective hinj]; exact hg₁nd
      have hσh₁nd : (h₁.map conj43).natDegree = 2 := by
        rw [natDegree_map_eq_of_injective hinj]; exact hh₁nd
      have hσg₁0 : g₁.map conj43 ≠ 0 := by
        intro hc
        apply hg₁0
        exact (Polynomial.map_injective conj43 hinj) (a₁ := g₁) (a₂ := 0)
          (by rw [hc]; simp)
      have hσh₁0 : h₁.map conj43 ≠ 0 := by
        intro hc
        apply hh₁0
        exact (Polynomial.map_injective conj43 hinj) (a₁ := h₁) (a₂ := 0)
          (by rw [hc]; simp)
      have hcg₁ : algebraMap ℚ K43 1 = (g₁ * (g₁.map conj43)).coeff 4 := by
        have hnd : (g₁ * (g₁.map conj43)).natDegree = 4 := by
          rw [natDegree_mul hg₁0 hσg₁0, hg₁nd, hσg₁nd]
        have e : (g₁ * (g₁.map conj43)).coeff 4
            = g₁.leadingCoeff * (g₁.map conj43).leadingCoeff := by
          have e0 : (g₁ * (g₁.map conj43)).coeff 4
              = (g₁ * (g₁.map conj43)).leadingCoeff := by
            rw [leadingCoeff, hnd]
          rw [e0, leadingCoeff_mul]
        rw [map_one, e]
        have hl1 : g₁.leadingCoeff = 1 := by
          rw [leadingCoeff, hg₁nd]; exact hg₁c2
        have hl2 : (g₁.map conj43).leadingCoeff = 1 := by
          rw [leadingCoeff, hσg₁nd, coeff_map, hg₁c2]
          exact map_one conj43
        rw [hl1, hl2, mul_one]
      have hch₁ : algebraMap ℚ K43 9 = (h₁ * (h₁.map conj43)).coeff 4 := by
        have hnd : (h₁ * (h₁.map conj43)).natDegree = 4 := by
          rw [natDegree_mul hh₁0 hσh₁0, hh₁nd, hσh₁nd]
        have e : (h₁ * (h₁.map conj43)).coeff 4
            = h₁.leadingCoeff * (h₁.map conj43).leadingCoeff := by
          have e0 : (h₁ * (h₁.map conj43)).coeff 4
              = (h₁ * (h₁.map conj43)).leadingCoeff := by
            rw [leadingCoeff, hnd]
          rw [e0, leadingCoeff_mul]
        rw [e]
        have hl1 : h₁.leadingCoeff = algebraMap ℚ K43 3 := by
          rw [leadingCoeff, hh₁nd, hh₁def, coeff_C_mul]
          exact hcgch
        have hl2 : (h₁.map conj43).leadingCoeff = algebraMap ℚ K43 3 := by
          rw [leadingCoeff, hσh₁nd, coeff_map, hh₁def, coeff_C_mul, hcgch,
            conj43_alg]
        rw [hl1, hl2, ← map_mul]
        have hnum : (3 : ℚ) * 3 = 9 := by norm_num
        rw [hnum]
      obtain ⟨GQ, hGQnd, hGQc4, hGQmap⟩ := descend_norm hg₁nd one_ne_zero hcg₁
      obtain ⟨HQ, hHQnd, hHQc4, hHQmap⟩ := descend_norm hh₁nd (by norm_num) hch₁
      have hGH : GQ * HQ = psi3Q ^ 2 := by
        apply Polynomial.map_injective (algebraMap ℚ K43) alg_inj
        rw [Polynomial.map_mul, hGQmap, hHQmap]
        have e1 : (psi3Q ^ 2).map (algebraMap ℚ K43) = psi3K43 ^ 2 := by
          show (psi3Q ^ 2).map (algebraMap ℚ K43)
            = (psi3Q.map (algebraMap ℚ K43)) ^ 2
          rw [Polynomial.map_pow]
        rw [e1]
        have e2 : (g₁ * (g₁.map conj43)) * (h₁ * (h₁.map conj43))
            = (g₁ * h₁) * ((g₁ * h₁).map conj43) := by
          conv_rhs => rw [Polynomial.map_mul]
          ring
        have hsq : psi3K43 ^ 2 = psi3K43 * psi3K43 := pow_two _
        rw [e2, hprod, map_conj43_psi3K43, hsq]
      have hprime : Prime psi3m :=
        (UniqueFactorizationMonoid.irreducible_iff_prime).mp psi3m_irreducible
      have hdvd2 : psi3m ∣ GQ * HQ := by
        have h1 : psi3m ∣ psi3Q ^ 2 := by
          have e : psi3Q = C 3 * psi3m := by
            rw [psi3m, ← mul_assoc, ← C_mul]
            have hm : (3 : ℚ) * (3 : ℚ)⁻¹ = 1 := by norm_num
            rw [hm, C_1, one_mul]
          rw [e]
          exact ⟨(C 3) ^ 2 * psi3m, by ring⟩
        rwa [← hGH] at h1
      rcases hprime.dvd_or_dvd hdvd2 with hdvdG | hdvdH
      · obtain ⟨w, hw⟩ := hdvdG
        have hψ0 : psi3m ≠ 0 := psi3m_irreducible.ne_zero
        have hw0 : w ≠ 0 := by
          intro hc
          rw [hc, mul_zero] at hw
          rw [hw] at hGQnd
          simp at hGQnd
        have hdeg : psi3m.natDegree + w.natDegree = 4 := by
          have e : GQ.natDegree = psi3m.natDegree + w.natDegree := by
            rw [hw, natDegree_mul hψ0 hw0]
          rw [hGQnd] at e
          exact e.symm
        rw [psi3m_natDegree] at hdeg
        have hwdeg : w.natDegree = 0 := by omega
        have hwC : w = C (w.coeff 0) := eq_C_of_natDegree_eq_zero hwdeg
        have hc0 : w.coeff 0 ≠ 0 := by
          intro hc
          apply hw0
          rw [hwC, hc]
          exact map_zero _
        have hm4 : psi3m.coeff 4 = 1 := by
          have hlc : psi3m.leadingCoeff = 1 := psi3m_monic
          rw [← psi3m_natDegree]
          exact hlc
        have hceq : w.coeff 0 = 1 := by
          have e : GQ.coeff 4 = (psi3m * w).coeff 4 := by rw [hw]
          rw [hwC, coeff_mul_C, hm4, one_mul, hGQc4] at e
          exact e.symm
        have hw1 : w = 1 := by
          rw [hwC, hceq]
          exact C_1
        have hGQeq : GQ = psi3m := by
          rw [hw, hw1, mul_one]
        have key : g₁ * (g₁.map conj43) = psi3mK := by
          rw [← hGQmap, hGQeq]
          rfl
        exact (eq_psi3mK_of_monic_quad hg₁nd hg₁c2 key).elim
      · obtain ⟨w, hw⟩ := hdvdH
        have hψ0 : psi3m ≠ 0 := psi3m_irreducible.ne_zero
        have hw0 : w ≠ 0 := by
          intro hc
          rw [hc, mul_zero] at hw
          rw [hw] at hHQnd
          simp at hHQnd
        have hdeg : psi3m.natDegree + w.natDegree = 4 := by
          have e : HQ.natDegree = psi3m.natDegree + w.natDegree := by
            rw [hw, natDegree_mul hψ0 hw0]
          rw [hHQnd] at e
          exact e.symm
        rw [psi3m_natDegree] at hdeg
        have hwdeg : w.natDegree = 0 := by omega
        have hwC : w = C (w.coeff 0) := eq_C_of_natDegree_eq_zero hwdeg
        have hc0 : w.coeff 0 ≠ 0 := by
          intro hc
          apply hw0
          rw [hwC, hc]
          exact map_zero _
        have hm4 : psi3m.coeff 4 = 1 := by
          have hlc : psi3m.leadingCoeff = 1 := psi3m_monic
          rw [← psi3m_natDegree]
          exact hlc
        have hceq : w.coeff 0 = 9 := by
          have e : HQ.coeff 4 = (psi3m * w).coeff 4 := by rw [hw]
          rw [hwC, coeff_mul_C, hm4, one_mul, hHQc4] at e
          exact e.symm
        have hw9 : w = C 9 := by
          rw [hwC, hceq]
        have hHQeq : HQ = C 9 * psi3m := by
          rw [hw, hw9, mul_comm]
        set u' : K43[X] := C (algebraMap ℚ K43 (1/3)) * h₁ with hu'def
        have hu'c2 : u'.coeff 2 = 1 := by
          rw [hu'def, coeff_C_mul, hh₁def, coeff_C_mul, hcgch, ← map_mul]
          have hnum : (1 / 3 : ℚ) * 3 = 1 := by norm_num
          rw [hnum, map_one]
        have hu'nd : u'.natDegree = 2 := by
          apply le_antisymm
          · rw [hu'def]
            exact (natDegree_C_mul_le _ _).trans hh₁nd.le
          · exact le_natDegree_of_ne_zero (by rw [hu'c2]; exact one_ne_zero)
        have hu'eq : u' * (u'.map conj43) = psi3mK := by
          have hσ : (C (algebraMap ℚ K43 (1/3)) * h₁).map conj43
              = C (algebraMap ℚ K43 (1/3)) * (h₁.map conj43) := by
            rw [Polynomial.map_mul, Polynomial.map_C, conj43_alg]
          have e1 : (C (algebraMap ℚ K43 (1/3)) * h₁)
                * (C (algebraMap ℚ K43 (1/3)) * (h₁.map conj43))
              = (C (algebraMap ℚ K43 (1/3)) * C (algebraMap ℚ K43 (1/3)))
                * (h₁ * (h₁.map conj43)) := by ring
          have e2 : (C (algebraMap ℚ K43 (1/3)) * C (algebraMap ℚ K43 (1/3)))
                * (C (algebraMap ℚ K43 9) * psi3mK) = psi3mK := by
            have s1 : algebraMap ℚ K43 (1/3) * algebraMap ℚ K43 (1/3)
                = algebraMap ℚ K43 (1/9) := by
              rw [← map_mul]
              congr 1
              norm_num
            have s2 : algebraMap ℚ K43 (1/9) * algebraMap ℚ K43 9 = 1 := by
              rw [← map_mul]
              have hnum : (1 / 9 : ℚ) * 9 = 1 := by norm_num
              rw [hnum, map_one]
            calc (C (algebraMap ℚ K43 (1/3)) * C (algebraMap ℚ K43 (1/3)))
                  * (C (algebraMap ℚ K43 9) * psi3mK)
                = (C (algebraMap ℚ K43 (1/3) * algebraMap ℚ K43 (1/3)))
                    * (C (algebraMap ℚ K43 9) * psi3mK) := by rw [← C_mul]
              _ = C (algebraMap ℚ K43 (1/9))
                    * (C (algebraMap ℚ K43 9) * psi3mK) := by rw [s1]
              _ = (C (algebraMap ℚ K43 (1/9)) * C (algebraMap ℚ K43 9))
                    * psi3mK := by ring
              _ = C (algebraMap ℚ K43 (1/9) * algebraMap ℚ K43 9)
                    * psi3mK := by rw [← C_mul]
              _ = C 1 * psi3mK := by rw [s2]
              _ = psi3mK := by rw [C_1, one_mul]
          rw [hu'def, hσ, e1, ← hHQmap, hHQeq, Polynomial.map_mul,
            Polynomial.map_C]
          exact e2
        exact (eq_psi3mK_of_monic_quad hu'nd hu'c2 hu'eq).elim
    · have hhdeg1 : h.natDegree = 1 := by omega
      have hgh' : psi3K43 = h * g := by rw [hgh, mul_comm]
      exact (psi3K43_no_linear_factor hhdeg1 hgh').elim
    · have hhdeg0 : h.natDegree = 0 := by omega
      exact Or.inr ((isUnit_iff_natDegree_eq_zero_of_ne_zero hh0).mpr hhdeg0)

/-! ### INPUT A — `3 ∣ Module.finrank K43 ↥XField`

Route (PART-REPORT §3): the resolvent cubic of `ψ₃`. For the roots
`a b c d` of `Ψ₃` in `Kbar`, the pair sum `θ = a*b + c*d` lies in
`XField`, and its minimal polynomial over `K43` is the resolvent cubic
`resK = X³ + 2X² + (4/3)X − 617/9`. Irreducibility of the resolvent
cubic: over `ℚ` by reduction mod `7` of the monic integral model
`Y³ + 6Y² + 12Y − 1851` (roots `3θᵢ`), and over `K43` by the root
exclusion `minpoly.natDegree_le` against `finrank_K43 = 2`. Hence
`Module.finrank K43 K43⟮θ⟯ = 3`, and the tower law through
`K43⟮θ⟯ ≤ XField` (via `IntermediateField.restrict`) finishes.
At this pin `finrank` is `Module.finrank` (there is no
`FiniteDimensional.finrank` constant). -/

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The monic integral model `Y³ + 6Y² + 12Y − 1851` of the resolvent
cubic of `ψ₃` (roots `3θᵢ` where `θᵢ` runs over the pair sums). -/
noncomputable def sZ : ℤ[X] :=
  X ^ 3 + C 6 * X ^ 2 + C 12 * X - C 1851

/-- `sZ` reduced mod `7`. -/
noncomputable def s7 : (ZMod 7)[X] := sZ.map (Int.castRingHom (ZMod 7))

theorem sZ_natDegree : sZ.natDegree = 3 := by
  have h : (X ^ 3 + C 6 * X ^ 2 + C 12 * X - C 1851 : ℤ[X]).natDegree
      = 3 := by
    compute_degree!
  exact h

theorem sZ_monic : sZ.Monic := by
  show sZ.coeff sZ.natDegree = 1
  rw [sZ_natDegree]
  simp only [sZ, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  norm_num

theorem s7_monic : s7.Monic := sZ_monic.map _

theorem s7_natDegree : s7.natDegree = 3 := by
  show (sZ.map _).natDegree = 3
  rw [sZ_monic.natDegree_map]
  exact sZ_natDegree

theorem s7_ne_zero : s7 ≠ 0 := by
  intro h
  have h2 := s7_natDegree
  rw [h] at h2
  simp at h2

theorem sZ_coeff_two : sZ.coeff 2 = 6 := by
  simp only [sZ, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem sZ_coeff_one : sZ.coeff 1 = 12 := by
  simp only [sZ, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem sZ_coeff_zero : sZ.coeff 0 = -1851 := by
  simp only [sZ, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem s7_coeff_two : s7.coeff 2 = 6 := by
  rw [s7, coeff_map, sZ_coeff_two]
  decide

theorem s7_coeff_one : s7.coeff 1 = 5 := by
  rw [s7, coeff_map, sZ_coeff_one]
  decide

theorem s7_coeff_zero : s7.coeff 0 = 4 := by
  rw [s7, coeff_map, sZ_coeff_zero]
  decide

theorem s7_eval : ∀ x : ZMod 7, s7.eval x
    = x^3 + 6*x^2 + 12*x - 1851 := by
  intro x
  simp [s7, sZ]

theorem s7_no_root : ∀ x : ZMod 7, x^3 + 6*x^2 + 5*x + 4 ≠ 0 := by decide

theorem s7_eval_red : ∀ x : ZMod 7, s7.eval x = x^3 + 6*x^2 + 5*x + 4 := by
  have h2 : ∀ x : ZMod 7, x^3 + 6*x^2 + 12*x - 1851
      = x^3 + 6*x^2 + 5*x + 4 := by decide
  intro x
  rw [s7_eval x]
  exact h2 x

/-- The resolvent model is irreducible mod `7`: a cubic with no root
in `ZMod 7` (the degree split `1 + 2` is the only nontrivial one). -/
theorem s7_irreducible : Irreducible s7 := by
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 : s7.natDegree = 0 :=
      (isUnit_iff_natDegree_eq_zero_of_ne_zero s7_ne_zero).mp hu
    rw [s7_natDegree] at h0
    exact absurd h0 (by norm_num)
  · intro g h hgh
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hgh
      exact s7_ne_zero hgh
    have hh0 : h ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hgh
      exact s7_ne_zero hgh
    have hd : g.natDegree + h.natDegree = 3 := by
      have h2 : s7.natDegree = (g * h).natDegree := congrArg natDegree hgh
      rw [natDegree_mul hg0 hh0, s7_natDegree] at h2
      exact h2.symm
    have hg_le : g.natDegree ≤ 3 := by omega
    interval_cases hgdeg : g.natDegree
    · exact Or.inl ((isUnit_iff_natDegree_eq_zero_of_ne_zero hg0).mpr hgdeg)
    · obtain ⟨r, hr⟩ := exists_eval_eq_zero_of_natDegree_eq_one hgdeg
      have h3 : s7.eval r = 0 := by
        rw [hgh, eval_mul, hr, zero_mul]
      exact absurd (s7_eval_red r ▸ h3) (s7_no_root r)
    · have hhdeg : h.natDegree = 1 := by omega
      obtain ⟨r, hr⟩ := exists_eval_eq_zero_of_natDegree_eq_one hhdeg
      have h3 : s7.eval r = 0 := by
        rw [hgh, eval_mul, hr, mul_zero]
      exact absurd (s7_eval_red r ▸ h3) (s7_no_root r)
    · have hhdeg : h.natDegree = 0 := by omega
      exact Or.inr ((isUnit_iff_natDegree_eq_zero_of_ne_zero hh0).mpr hhdeg)

theorem sZ_irreducible : Irreducible sZ :=
  Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 7)) sZ
    sZ_monic s7_irreducible

/-- The model `sZ` over `ℚ`. -/
noncomputable def sQ : ℚ[X] :=
  X ^ 3 + 6 * X ^ 2 + 12 * X - 1851

theorem sQ_map : sZ.map (algebraMap ℤ ℚ) = sQ := by
  simp [sQ, sZ]

theorem sQ_irreducible : Irreducible sQ := by
  have h := (sZ_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    sZ_irreducible
  rwa [sQ_map] at h

theorem sQ_eval : ∀ x : ℚ, sQ.eval x
    = x^3 + 6*x^2 + 12*x - 1851 := by
  intro x
  simp [sQ]

/-- The resolvent cubic of `ψ₃` over `ℚ`:
`X³ + 2X² + (4/3)X − 617/9`, with roots the pair sums
`x₁x₂ + x₃x₄`, `x₁x₃ + x₂x₄`, `x₁x₄ + x₂x₃`. -/
noncomputable def resQ : ℚ[X] :=
  X ^ 3 + C 2 * X ^ 2 + C (4 / 3) * X - C (617 / 9)

theorem resQ_natDegree : resQ.natDegree = 3 := by
  have h : (X ^ 3 + C 2 * X ^ 2 + C (4 / 3) * X - C (617 / 9) : ℚ[X]).natDegree
      = 3 := by
    compute_degree!
  exact h

theorem resQ_ne_zero : resQ ≠ 0 := by
  intro h
  have h2 := resQ_natDegree
  rw [h] at h2
  simp at h2

theorem resQ_monic : resQ.Monic := by
  show resQ.coeff resQ.natDegree = 1
  rw [resQ_natDegree]
  simp only [resQ, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  norm_num

theorem resQ_eval : ∀ x : ℚ, resQ.eval x
    = x^3 + 2*x^2 + (4/3)*x - 617/9 := by
  intro x
  simp [resQ]

theorem sQ_comp : sQ.comp (C 3 * X) = C 27 * resQ := by
  apply Polynomial.funext
  intro x
  rw [eval_comp]
  simp only [eval_mul, eval_C, eval_X]
  rw [sQ_eval, resQ_eval]
  ring

/-- The resolvent cubic is irreducible over `ℚ`. -/
theorem resQ_irreducible : Irreducible resQ := by
  have h1 : Irreducible (sQ.comp (C 3 * X)) :=
    irreducible_comp_linear sQ_irreducible 3 (by norm_num)
  rw [sQ_comp] at h1
  have hunit : IsUnit (C (27 : ℚ)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
  rw [mul_comm] at h1
  exact (associated_mul_unit_left resQ (C (27 : ℚ)) hunit).irreducible h1

/-- The resolvent cubic descended to `K43[X]`. -/
noncomputable def resK : K43[X] := resQ.map (algebraMap ℚ K43)

theorem resK_natDegree : resK.natDegree = 3 := by
  rw [resK, natDegree_map, resQ_natDegree]

theorem resK_ne_zero : resK ≠ 0 := by
  intro h
  have h2 := resK_natDegree
  rw [h] at h2
  simp at h2

theorem resK_monic : resK.Monic := resQ_monic.map _

theorem resK_map_Kbar :
    resK.map (algebraMap K43 Kbar) = resQ.map (algebraMap ℚ Kbar) := by
  rw [resK, Polynomial.map_map]
  congr 1

/-- `resK` has no root in `K43`: a root's minimal polynomial over `ℚ`
would divide `resQ` with degree `≤ [K43 : ℚ] = 2 < 3`. -/
theorem resK_no_root (r : K43) : resK.eval r ≠ 0 := by
  intro hroot
  have haeval : aeval r resQ = 0 := by
    have e : aeval r resQ = resK.eval r := by
      rw [aeval_def, resK, eval_map]
    rw [e]
    exact hroot
  have hint : IsIntegral ℚ r := IsIntegral.of_finite ℚ r
  have hdvd : minpoly ℚ r ∣ resQ := minpoly.dvd ℚ r haeval
  have hpos : 0 < (minpoly ℚ r).natDegree := minpoly.natDegree_pos hint
  have hle : (minpoly ℚ r).natDegree ≤ 2 := by
    have h2 : (minpoly ℚ r).natDegree ≤ Module.finrank ℚ K43 :=
      minpoly.natDegree_le r
    rwa [finrank_K43] at h2
  obtain ⟨w, hw⟩ := hdvd
  rcases resQ_irreducible.isUnit_or_isUnit hw with hunit | hunit
  · have h0 : (minpoly ℚ r).natDegree = 0 :=
      (isUnit_iff_natDegree_eq_zero_of_ne_zero (minpoly.ne_zero hint)).mp hunit
    omega
  · have hw0 : w ≠ 0 := by
      intro hc
      rw [hc, mul_zero] at hw
      exact resQ_ne_zero hw
    have hdeg : resQ.natDegree = (minpoly ℚ r).natDegree + w.natDegree := by
      rw [hw, natDegree_mul (minpoly.ne_zero hint) hw0]
    have hwdeg : w.natDegree = 0 :=
      (isUnit_iff_natDegree_eq_zero_of_ne_zero hw0).mp hunit
    rw [resQ_natDegree, hwdeg] at hdeg
    omega

/-- The resolvent cubic is irreducible over `K43`: a cubic over a field
with no root in the field. -/
theorem resK_irreducible : Irreducible resK := by
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 : resK.natDegree = 0 :=
      (isUnit_iff_natDegree_eq_zero_of_ne_zero resK_ne_zero).mp hu
    rw [resK_natDegree] at h0
    exact absurd h0 (by norm_num)
  · intro g h hgh
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hgh
      exact resK_ne_zero hgh
    have hh0 : h ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hgh
      exact resK_ne_zero hgh
    have hd : g.natDegree + h.natDegree = 3 := by
      have h2 : resK.natDegree = (g * h).natDegree := congrArg natDegree hgh
      rw [natDegree_mul hg0 hh0, resK_natDegree] at h2
      exact h2.symm
    have hg_le : g.natDegree ≤ 3 := by omega
    interval_cases hgdeg : g.natDegree
    · exact Or.inl ((isUnit_iff_natDegree_eq_zero_of_ne_zero hg0).mpr hgdeg)
    · obtain ⟨r, hr⟩ := exists_eval_eq_zero_of_natDegree_eq_one hgdeg
      have h3 : resK.eval r = 0 := by
        rw [hgh, eval_mul, hr, zero_mul]
      exact absurd h3 (resK_no_root r)
    · have hhdeg : h.natDegree = 1 := by omega
      obtain ⟨r, hr⟩ := exists_eval_eq_zero_of_natDegree_eq_one hhdeg
      have h3 : resK.eval r = 0 := by
        rw [hgh, eval_mul, hr, mul_zero]
      exact absurd h3 (resK_no_root r)
    · have hhdeg : h.natDegree = 0 := by omega
      exact Or.inr ((isUnit_iff_natDegree_eq_zero_of_ne_zero hh0).mpr hhdeg)

/-! ### INPUT A — `Ψ₃` over `Kbar`: separability and the four roots -/

theorem Psi3_eq_map : E143KbarCurve.Ψ₃ = psi3Q.map (algebraMap ℚ Kbar) := by
  rw [← psi3K43_map_Kbar, psi3K43, Polynomial.map_map]
  congr 1

theorem Psi3_natDegree : E143KbarCurve.Ψ₃.natDegree = 4 := by
  rw [Psi3_eq_map, natDegree_map, psi3Q_natDegree]

theorem Psi3_ne_zero : E143KbarCurve.Ψ₃ ≠ 0 := by
  intro h
  have h2 := Psi3_natDegree
  rw [h] at h2
  simp at h2

theorem Psi3_coeff (n : ℕ) :
    E143KbarCurve.Ψ₃.coeff n = algebraMap ℚ Kbar (psi3Q.coeff n) := by
  rw [Psi3_eq_map, coeff_map]

/-- `ψ₃` is separable over `ℚ`: irreducible over a field of
characteristic zero. -/
theorem psi3Q_separable : psi3Q.Separable := psi3Q_irreducible.separable

theorem Psi3_separable : E143KbarCurve.Ψ₃.Separable := by
  rw [Psi3_eq_map]
  exact psi3Q_separable.map

theorem Psi3_splits : E143KbarCurve.Ψ₃.Splits := IsAlgClosed.splits _

theorem Psi3_card_roots : E143KbarCurve.Ψ₃.roots.card = 4 := by
  have h := Psi3_splits.natDegree_eq_card_roots
  rw [Psi3_natDegree] at h
  exact h.symm

theorem Psi3_nodup_roots : E143KbarCurve.Ψ₃.roots.Nodup :=
  nodup_roots Psi3_separable

theorem Psi3_rootSet_eq :
    E143KbarCurve.Ψ₃.rootSet Kbar = ↑(E143KbarCurve.Ψ₃.roots.toFinset) := by
  ext x
  simp [rootSet, aroots]

/-- **INPUT A**: `3 ∣ Module.finrank K43 ↥XField`.

The pair sum `θ = a*b + c*d` of the roots of `Ψ₃` lies in `XField` and
has minimal polynomial `resK` of degree `3` over `K43`; the tower law
through `K43⟮θ⟯ ≤ XField` finishes. (At this pin `finrank` is
`Module.finrank`; there is no `FiniteDimensional.finrank` constant.) -/
theorem three_dvd_finrank_XField :
    3 ∣ Module.finrank K43 ↥XField := by
  have hcard : (E143KbarCurve.Ψ₃.roots.toFinset).card = 4 := by
    rw [Multiset.toFinset_card_of_nodup Psi3_nodup_roots, Psi3_card_roots]
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hfin⟩ :=
    Finset.card_eq_four.mp hcard
  have hroots : E143KbarCurve.Ψ₃.roots = ({a, b, c, d} : Finset Kbar).val := by
    rw [← hfin, Multiset.toFinset_val, Multiset.Nodup.dedup Psi3_nodup_roots]
  have hval : ({a, b, c, d} : Finset Kbar).val
      = a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 := by
    rw [Finset.insert_val_of_notMem (by simp [hab, hac, had]),
      Finset.insert_val_of_notMem (by simp [hbc, hbd]),
      Finset.insert_val_of_notMem (by simp [hcd])]
    rfl
  have hlc : E143KbarCurve.Ψ₃.leadingCoeff = 3 := by
    rw [leadingCoeff, Psi3_natDegree, Psi3_coeff 4, psi3Q_coeff_four]
    simp
  have hfact : E143KbarCurve.Ψ₃
      = C (3 : Kbar) * ((X - C a) * (X - C b) * (X - C c) * (X - C d)) := by
    have h := Psi3_splits.eq_prod_roots
    rw [hlc, hroots, hval] at h
    rw [h]
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
      Multiset.prod_zero, mul_one]
    ring
  have hexp : (X - C a) * (X - C b) * (X - C c) * (X - C d)
      = X ^ 4 - C (a + b + c + d) * X ^ 3
        + C (a * b + a * c + a * d + b * c + b * d + c * d) * X ^ 2
        - C (a * b * c + a * b * d + a * c * d + b * c * d) * X
        + C (a * b * c * d) := by
    simp only [C_add, C_mul]
    ring
  -- Vieta: the elementary symmetric functions of the roots.
  have hc3 := congrArg (fun q : Kbar[X] => q.coeff 3) hfact
  rw [Psi3_coeff 3, psi3Q_coeff_three, hexp] at hc3
  have hvalm4 : algebraMap ℚ Kbar (-4 : ℚ) = (-4 : Kbar) := by simp
  rw [hvalm4] at hc3
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C]
    at hc3
  norm_num at hc3
  have he1 : a + b + c + d = (4 : Kbar) / 3 := by
    linear_combination hc3 / 3
  have hc2 := congrArg (fun q : Kbar[X] => q.coeff 2) hfact
  rw [Psi3_coeff 2, psi3Q_coeff_two, hexp] at hc2
  have hvalm6 : algebraMap ℚ Kbar (-6 : ℚ) = (-6 : Kbar) := by simp
  rw [hvalm6] at hc2
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C]
    at hc2
  norm_num at hc2
  have he2 : a * b + a * c + a * d + b * c + b * d + c * d
      = (-2 : Kbar) := by
    linear_combination -hc2 / 3
  have hc1 := congrArg (fun q : Kbar[X] => q.coeff 1) hfact
  rw [Psi3_coeff 1, psi3Q_coeff_one, hexp] at hc1
  have hvalm21 : algebraMap ℚ Kbar (-21 : ℚ) = (-21 : Kbar) := by simp
  rw [hvalm21] at hc1
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C]
    at hc1
  norm_num at hc1
  have he3 : a * b * c + a * b * d + a * c * d + b * c * d
      = (7 : Kbar) := by
    linear_combination hc1 / 3
  have hc0 := congrArg (fun q : Kbar[X] => q.coeff 0) hfact
  rw [Psi3_coeff 0, psi3Q_coeff_zero, hexp] at hc0
  have hval6 : algebraMap ℚ Kbar (6 : ℚ) = (6 : Kbar) := by simp
  rw [hval6] at hc0
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C]
    at hc0
  norm_num at hc0
  have he4 : a * b * c * d = (2 : Kbar) := by
    linear_combination -hc0 / 3
  -- The resolvent cubic is the product of the three pair-sum factors.
  have hresid : (X - C (a * b + c * d)) * (X - C (a * c + b * d))
        * (X - C (a * d + b * c))
      = X ^ 3 - C (a * b + a * c + a * d + b * c + b * d + c * d) * X ^ 2
        + C ((a + b + c + d) * (a * b * c + a * b * d + a * c * d + b * c * d)
            - 4 * (a * b * c * d)) * X
        - C ((a + b + c + d) ^ 2 * (a * b * c * d)
            - 4 * (a * b + a * c + a * d + b * c + b * d + c * d)
              * (a * b * c * d)
            + (a * b * c + a * b * d + a * c * d + b * c * d) ^ 2) := by
    simp only [C_add, C_mul, C_pow, C_sub, C_ofNat]
    ring
  have hresKbar : resK.map (algebraMap K43 Kbar)
      = (X - C (a * b + c * d)) * (X - C (a * c + b * d))
        * (X - C (a * d + b * c)) := by
    rw [resK_map_Kbar, hresid, he1, he2, he3, he4]
    apply Polynomial.funext
    intro x
    rw [eval_map]
    simp only [resQ, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C,
      eval₂_X, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    have hm2 : algebraMap ℚ Kbar (2 : ℚ) = (2 : Kbar) := by simp
    have hm43 : algebraMap ℚ Kbar (4 / 3 : ℚ) = (4 : Kbar) / 3 := by
      simp [map_div₀]
    have hm6179 : algebraMap ℚ Kbar (617 / 9 : ℚ) = (617 : Kbar) / 9 := by
      simp [map_div₀]
    rw [hm2, hm43, hm6179]
    ring
  have haeval : aeval (a * b + c * d) resK = 0 := by
    have e : aeval (a * b + c * d) resK
        = (resK.map (algebraMap K43 Kbar)).eval (a * b + c * d) := by
      rw [aeval_def, eval_map]
    rw [e, hresKbar]
    simp [eval_mul, eval_sub, eval_X, eval_C]
  have hint : IsIntegral K43 (a * b + c * d) := ⟨resK, resK_monic, haeval⟩
  have hminpoly : minpoly K43 (a * b + c * d) = resK :=
    (minpoly.eq_of_irreducible_of_monic resK_irreducible haeval
      resK_monic).symm
  have hfr : Module.finrank K43
      ↥(IntermediateField.adjoin K43 {a * b + c * d}) = 3 := by
    rw [IntermediateField.adjoin.finrank hint, hminpoly, resK_natDegree]
  -- The roots, hence the pair sum `θ`, lie in `XField`.
  have hmem4 : ∀ x : Kbar, x ∈ ({a, b, c, d} : Finset Kbar) → x ∈ XField := by
    intro x hx
    have hx2 : x ∈ E143KbarCurve.Ψ₃.rootSet Kbar := by
      rw [Psi3_rootSet_eq, Finset.mem_coe, hfin]
      exact hx
    rw [XField_eq_adjoin_rootSet]
    exact IntermediateField.subset_adjoin K43 _ hx2
  have ha : a ∈ XField := hmem4 a (Finset.mem_insert_self a _)
  have hb : b ∈ XField :=
    hmem4 b (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
  have hc : c ∈ XField :=
    hmem4 c (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_self c _)))
  have hd : d ∈ XField :=
    hmem4 d (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))))
  have hθmem : a * b + c * d ∈ XField :=
    add_mem (mul_mem ha hb) (mul_mem hc hd)
  -- Tower law through `K43⟮θ⟯ ≤ XField`.
  have hle : IntermediateField.adjoin K43 {a * b + c * d} ≤ XField := by
    rw [IntermediateField.adjoin_le_iff]
    exact Set.singleton_subset_iff.mpr hθmem
  have hfr0 : Module.finrank K43 ↥(IntermediateField.restrict hle) = 3 := by
    rw [← hfr]
    exact ((IntermediateField.restrictAlgEquiv hle).toLinearEquiv.finrank_eq).symm
  have htower := Module.finrank_mul_finrank K43
    ↥(IntermediateField.restrict hle) ↥XField
  rw [hfr0] at htower
  exact ⟨_, htower.symm⟩


/-! ### NORM-EVAL — `N_{K43(x*)/K43}(D(x*)) = r₀`

The norm evaluation of PART-REPORT §3, step 3: for `x*` a root of `Ψ₃`,
`N_{K43⟮x*⟯/K43}(D(x*)) = ∏ᵢ D(xᵢ) = r₀ = −3455881/27`, the product over
the four roots of `Ψ₃`. The embeddings of the stem field are enumerated by
`IntermediateField.algHomAdjoinIntegralEquiv`; the product over the roots
is evaluated by Viète's formulas (the Stage 3 symmetric values) together
with one formal symmetric-polynomial identity, proved by `ring`. -/

/-- The discriminant-side polynomial `D(X) = 4X³ − 4X² − 4X − 7` over `ℚ`:
on the curve, `(2y + 1)² = D(x)`. -/
noncomputable def DpolyQ : ℚ[X] := C 4 * X ^ 3 - C 4 * X ^ 2 - C 4 * X - C 7

/-- `D` descended to `K43`. -/
noncomputable def DpolyK43 : K43[X] := DpolyQ.map (algebraMap ℚ K43)

/-- `D` over `Kbar`. -/
noncomputable def DpolyKbar : Kbar[X] := DpolyQ.map (algebraMap ℚ Kbar)

theorem DpolyK43_map_Kbar : DpolyK43.map (algebraMap K43 Kbar) = DpolyKbar := by
  rw [DpolyK43, DpolyKbar, Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ K43 Kbar]

theorem DpolyKbar_eval (x : Kbar) :
    DpolyKbar.eval x = 4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7 := by
  simp [DpolyKbar, DpolyQ]

theorem psi3mK_monic : psi3mK.Monic := psi3m_monic.map _

/-- `ψ₃` over `ℚ` is `3` times its monic model `psi3m`. -/
theorem psi3Q_eq_C_mul_psi3m : psi3Q = C 3 * psi3m := by
  rw [psi3m, ← mul_assoc, ← C_mul]
  norm_num

/-- `ψ₃` over `K43` is `3` times its monic model `psi3mK`. -/
theorem psi3K43_eq_C_mul_psi3mK :
    psi3K43 = C (algebraMap ℚ K43 3) * psi3mK := by
  rw [psi3mK, psi3K43, psi3Q_eq_C_mul_psi3m, Polynomial.map_mul, Polynomial.map_C]

theorem psi3mK_irreducible : Irreducible psi3mK := by
  have h3 : (algebraMap ℚ K43) (3 : ℚ) ≠ 0 := by
    intro h
    have h30 : (3 : ℚ) = 0 := alg_inj (by rw [h, map_zero])
    norm_num at h30
  have hunit : IsUnit (C (algebraMap ℚ K43 (3 : ℚ))) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr h3)
  exact (irreducible_isUnit_mul hunit).mp
    (psi3K43_eq_C_mul_psi3mK ▸ psi3K43_irreducible)

theorem psi3mK_map_Kbar :
    psi3mK.map (algebraMap K43 Kbar)
      = C (algebraMap ℚ Kbar (3 : ℚ)⁻¹) * E143KbarCurve.Ψ₃ := by
  rw [psi3mK, Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ K43 Kbar, psi3m,
    Polynomial.map_mul, Polynomial.map_C, ← Psi3_eq_map]

theorem aeval_psi3mK_eq_zero_of_isRoot {a : Kbar}
    (ha : E143KbarCurve.Ψ₃.IsRoot a) : aeval a psi3mK = 0 := by
  have h : (psi3mK.map (algebraMap K43 Kbar)).eval a = 0 := by
    rw [psi3mK_map_Kbar, eval_mul, eval_C,
      show E143KbarCurve.Ψ₃.eval a = 0 from ha, mul_zero]
  rwa [aeval_def, eval₂_eq_eval_map]

theorem isIntegral_of_psi3_isRoot {a : Kbar} (ha : E143KbarCurve.Ψ₃.IsRoot a) :
    IsIntegral K43 a :=
  ⟨psi3mK, psi3mK_monic, aeval_psi3mK_eq_zero_of_isRoot ha⟩

theorem minpoly_eq_psi3mK_of_isRoot {a : Kbar} (ha : E143KbarCurve.Ψ₃.IsRoot a) :
    minpoly K43 a = psi3mK :=
  (minpoly.eq_of_irreducible_of_monic psi3mK_irreducible
    (aeval_psi3mK_eq_zero_of_isRoot ha) psi3mK_monic).symm

theorem aroots_minpoly_eq_roots_of_isRoot {a : Kbar}
    (ha : E143KbarCurve.Ψ₃.IsRoot a) :
    (minpoly K43 a).aroots Kbar = E143KbarCurve.Ψ₃.roots := by
  have hc : (algebraMap ℚ Kbar) (3 : ℚ)⁻¹ ≠ 0 := by
    intro h
    have h0 : (algebraMap ℚ Kbar) ((3 : ℚ)⁻¹) = (algebraMap ℚ Kbar) 0 := by
      rw [h, map_zero]
    have h1 : (3 : ℚ)⁻¹ = 0 := (FaithfulSMul.algebraMap_injective ℚ Kbar) h0
    norm_num at h1
  rw [minpoly_eq_psi3mK_of_isRoot ha]
  show (psi3mK.map (algebraMap K43 Kbar)).roots = E143KbarCurve.Ψ₃.roots
  rw [psi3mK_map_Kbar, Polynomial.roots_C_mul _ hc]

/-- The product of `D` over the four roots of `Ψ₃` is `r₀`. -/
theorem prod_roots_DpolyKbar :
    (E143KbarCurve.Ψ₃.roots.map (fun r => DpolyKbar.eval r)).prod
      = algebraMap ℚ Kbar (-3455881 / 27) := by
  have hcard : (E143KbarCurve.Ψ₃.roots.toFinset).card = 4 := by
    rw [Multiset.toFinset_card_of_nodup Psi3_nodup_roots, Psi3_card_roots]
  obtain ⟨r1, r2, r3, r4, h12, h13, h14, h23, h24, h34, hfin⟩ :=
    Finset.card_eq_four.mp hcard
  have hroots : E143KbarCurve.Ψ₃.roots = ({r1, r2, r3, r4} : Finset Kbar).val := by
    rw [← hfin, Multiset.toFinset_val, Multiset.Nodup.dedup Psi3_nodup_roots]
  have hval : ({r1, r2, r3, r4} : Finset Kbar).val
      = r1 ::ₘ r2 ::ₘ r3 ::ₘ r4 ::ₘ 0 := by
    rw [Finset.insert_val_of_notMem (by simp [h12, h13, h14]),
      Finset.insert_val_of_notMem (by simp [h23, h24]),
      Finset.insert_val_of_notMem (by simp [h34])]
    rfl
  have hlc : E143KbarCurve.Ψ₃.leadingCoeff = 3 := by
    rw [leadingCoeff, Psi3_natDegree, Psi3_coeff 4, psi3Q_coeff_four]
    simp
  have hfact : E143KbarCurve.Ψ₃
      = C (3 : Kbar) * ((X - C r1) * (X - C r2) * (X - C r3) * (X - C r4)) := by
    have h := Psi3_splits.eq_prod_roots
    rw [hlc, hroots, hval] at h
    rw [h]
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
      Multiset.prod_zero, mul_one]
    ring
  have hexp : (X - C r1) * (X - C r2) * (X - C r3) * (X - C r4)
      = X ^ 4 - C (r1 + r2 + r3 + r4) * X ^ 3
        + C (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) * X ^ 2
        - C (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) * X
        + C (r1 * r2 * r3 * r4) := by
    simp only [C_add, C_mul]
    ring
  -- Vieta: the elementary symmetric functions of the roots (Stage 3 pattern).
  have hc3 := congrArg (fun q : Kbar[X] => q.coeff 3) hfact
  rw [Psi3_coeff 3, psi3Q_coeff_three, hexp] at hc3
  have hvalm4 : algebraMap ℚ Kbar (-4 : ℚ) = (-4 : Kbar) := by simp
  rw [hvalm4] at hc3
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C]
    at hc3
  norm_num at hc3
  have he1 : r1 + r2 + r3 + r4 = (4 : Kbar) / 3 := by
    linear_combination hc3 / 3
  have hc2 := congrArg (fun q : Kbar[X] => q.coeff 2) hfact
  rw [Psi3_coeff 2, psi3Q_coeff_two, hexp] at hc2
  have hvalm6 : algebraMap ℚ Kbar (-6 : ℚ) = (-6 : Kbar) := by simp
  rw [hvalm6] at hc2
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C]
    at hc2
  norm_num at hc2
  have he2 : r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4
      = (-2 : Kbar) := by
    linear_combination -hc2 / 3
  have hc1 := congrArg (fun q : Kbar[X] => q.coeff 1) hfact
  rw [Psi3_coeff 1, psi3Q_coeff_one, hexp] at hc1
  have hvalm21 : algebraMap ℚ Kbar (-21 : ℚ) = (-21 : Kbar) := by simp
  rw [hvalm21] at hc1
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C]
    at hc1
  norm_num at hc1
  have he3 : r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4
      = (7 : Kbar) := by
    linear_combination hc1 / 3
  have hc0 := congrArg (fun q : Kbar[X] => q.coeff 0) hfact
  rw [Psi3_coeff 0, psi3Q_coeff_zero, hexp] at hc0
  have hval6 : algebraMap ℚ Kbar (6 : ℚ) = (6 : Kbar) := by simp
  rw [hval6] at hc0
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C]
    at hc0
  norm_num at hc0
  have he4 : r1 * r2 * r3 * r4 = (2 : Kbar) := by
    linear_combination -hc0 / 3
  -- The product over the roots, expanded.
  have hprod : (E143KbarCurve.Ψ₃.roots.map (fun r => DpolyKbar.eval r)).prod
      = (4 * r1 ^ 3 - 4 * r1 ^ 2 - 4 * r1 - 7)
        * ((4 * r2 ^ 3 - 4 * r2 ^ 2 - 4 * r2 - 7)
        * ((4 * r3 ^ 3 - 4 * r3 ^ 2 - 4 * r3 - 7)
        * (4 * r4 ^ 3 - 4 * r4 ^ 2 - 4 * r4 - 7))) := by
    rw [hroots, hval]
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
      Multiset.prod_zero, mul_one, DpolyKbar_eval]
  rw [hprod]
  -- The formal symmetric identity: `∏ D(rᵢ) = F(e₁, e₂, e₃, e₄)`.
  have hF : (4 * r1 ^ 3 - 4 * r1 ^ 2 - 4 * r1 - 7)
        * ((4 * r2 ^ 3 - 4 * r2 ^ 2 - 4 * r2 - 7)
        * ((4 * r3 ^ 3 - 4 * r3 ^ 2 - 4 * r3 - 7)
        * (4 * r4 ^ 3 - 4 * r4 ^ 2 - 4 * r4 - 7)))
      = 2401 - 3104 * (r1 * r2 * r3 * r4) + 3584 * (r1 * r2 * r3 * r4) ^ 2 + 256 * (r1 * r2 * r3 * r4) ^ 3 - 6020 * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) + 3712 * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) * (r1 * r2 * r3 * r4) - 256 * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) * (r1 * r2 * r3 * r4) ^ 2 + 4144 * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) ^ 2 - 256 * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) ^ 2 * (r1 * r2 * r3 * r4) - 448 * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) ^ 3 - 1960 * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) - 4272 * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) * (r1 * r2 * r3 * r4) + 768 * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) * (r1 * r2 * r3 * r4) ^ 2 + 2128 * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) + 1600 * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) * (r1 * r2 * r3 * r4) + 448 * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) ^ 2 + 2352 * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) ^ 2 - 640 * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) ^ 2 * (r1 * r2 * r3 * r4) + 448 * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) ^ 2 * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) + 784 * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) ^ 3 + 1372 * (r1 + r2 + r3 + r4) - 4560 * (r1 + r2 + r3 + r4) * (r1 * r2 * r3 * r4) - 2368 * (r1 + r2 + r3 + r4) * (r1 * r2 * r3 * r4) ^ 2 - 336 * (r1 + r2 + r3 + r4) * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) - 1216 * (r1 + r2 + r3 + r4) * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) * (r1 * r2 * r3 * r4) - 1344 * (r1 + r2 + r3 + r4) * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) ^ 2 + 4900 * (r1 + r2 + r3 + r4) * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) + 192 * (r1 + r2 + r3 + r4) * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) * (r1 * r2 * r3 * r4) - 2800 * (r1 + r2 + r3 + r4) * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) - 784 * (r1 + r2 + r3 + r4) * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) ^ 2 + 1372 * (r1 + r2 + r3 + r4) ^ 2 + 3440 * (r1 + r2 + r3 + r4) ^ 2 * (r1 * r2 * r3 * r4) + 1120 * (r1 + r2 + r3 + r4) ^ 2 * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) - 784 * (r1 + r2 + r3 + r4) ^ 2 * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) - 1372 * (r1 + r2 + r3 + r4) ^ 3 := by
    ring
  rw [hF, he1, he2, he3, he4]
  have hcast : algebraMap ℚ Kbar (-3455881 / 27 : ℚ) = (-3455881 : Kbar) / 27 := by
    norm_num [map_div₀]
  rw [hcast]
  norm_num

/-- **NORM-EVAL** (PART-REPORT §3, step 3): for `x*` a root of `Ψ₃`, the
norm of `D(x*)` from the stem field `K43⟮x*⟯` down to `K43` equals
`r₀ = −3455881/27` (in `K43` via `ℚ`). -/
theorem norm_DpolyK43_aeval_gen {a : Kbar} (ha : E143KbarCurve.Ψ₃.IsRoot a) :
    Algebra.norm K43
        (aeval (IntermediateField.AdjoinSimple.gen K43 a) DpolyK43)
      = algebraMap ℚ K43 (-3455881 / 27) := by
  have ha_int : IsIntegral K43 a := isIntegral_of_psi3_isRoot ha
  have hnorm := Algebra.norm_eq_prod_embeddings K43 Kbar
    (aeval (IntermediateField.AdjoinSimple.gen K43 a) DpolyK43)
  have hstep1 : ∏ σ : ↥(IntermediateField.adjoin K43 {a}) →ₐ[K43] Kbar,
        σ (aeval (IntermediateField.AdjoinSimple.gen K43 a) DpolyK43)
      = ∏ x : {x // x ∈ (minpoly K43 a).aroots Kbar}, DpolyKbar.eval x.val :=
    (Fintype.prod_equiv (IntermediateField.algHomAdjoinIntegralEquiv K43 ha_int).symm
      (fun x : {x // x ∈ (minpoly K43 a).aroots Kbar} => DpolyKbar.eval x.val)
      (fun σ : ↥(IntermediateField.adjoin K43 {a}) →ₐ[K43] Kbar =>
        σ (aeval (IntermediateField.AdjoinSimple.gen K43 a) DpolyK43))
      (fun x => by
        rw [← Polynomial.aeval_algHom_apply,
          IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen,
          Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
          DpolyK43_map_Kbar])).symm
  have hstep2 : ∏ x : {x // x ∈ (minpoly K43 a).aroots Kbar}, DpolyKbar.eval x.val
      = ∏ x ∈ E143KbarCurve.Ψ₃.roots.toFinset, DpolyKbar.eval x :=
    (Finset.prod_subtype E143KbarCurve.Ψ₃.roots.toFinset
      (fun x => by
        rw [Multiset.mem_toFinset, aroots_minpoly_eq_roots_of_isRoot ha])
      (fun r => DpolyKbar.eval r)).symm
  have hstep3 : ∏ x ∈ E143KbarCurve.Ψ₃.roots.toFinset, DpolyKbar.eval x
      = (E143KbarCurve.Ψ₃.roots.map (fun r => DpolyKbar.eval r)).prod := by
    show (E143KbarCurve.Ψ₃.roots.toFinset.val.map (fun r => DpolyKbar.eval r)).prod
      = (E143KbarCurve.Ψ₃.roots.map (fun r => DpolyKbar.eval r)).prod
    rw [Multiset.toFinset_val, Multiset.Nodup.dedup Psi3_nodup_roots]
  rw [hstep1, hstep2, hstep3, prod_roots_DpolyKbar,
    IsScalarTower.algebraMap_apply ℚ K43 Kbar] at hnorm
  exact (FaithfulSMul.algebraMap_injective K43 Kbar) hnorm

/-! ### INPUT M₁: the order-3 fixed-field construction

§3's M₁ step. `XField/K43` is Galois — it is the splitting field of
`psi3K43` over `K43` — and INPUT A (`3 ∣ finrank K43 ↥XField`) gives,
by Cauchy, an automorphism `σ` of `↥XField` of order `3`. The field
`M₁` is the fixed field of the order-3 subgroup `⟨σ⟩`, transported to
`Kbar` along `XField.val`. The order-3 permutation of the four roots
of `ψ₃` in `↥XField` fixes one of them (`4 ≡ 1 [MOD 3]`, via
`Equiv.Perm.exists_fixed_point_of_prime`), and that root lies in the
fixed field; hence `K43(x*) ≤ M₁ ≤ XField` with `[XField : M₁] = 3`
(`IntermediateField.finrank_fixedField_eq_card`). -/

/-- The root set of the descended `psi3K43` in `Kbar` is the root set
of the tree's `Ψ₃`. -/
theorem psi3K43_rootSet_eq :
    psi3K43.rootSet Kbar = E143KbarCurve.Ψ₃.rootSet Kbar := by
  rw [Psi3_rootSet_eq]
  simp [rootSet, aroots, psi3K43_map_Kbar]

/-- `XField` is the adjoin of the root set of the descended `psi3K43`. -/
theorem XField_eq_adjoin_rootSet_psi3K43 :
    XField = IntermediateField.adjoin K43 (psi3K43.rootSet Kbar) := by
  rw [XField_eq_adjoin_rootSet, psi3K43_rootSet_eq]

/-- `↥XField` is the splitting field of `psi3K43` over `K43`. -/
instance : psi3K43.IsSplittingField K43 ↥XField := by
  rw [XField_eq_adjoin_rootSet_psi3K43]
  exact IntermediateField.adjoin_rootSet_isSplittingField (by
    rw [psi3K43_map_Kbar]; exact Psi3_splits)

instance : FiniteDimensional K43 ↥XField :=
  Polynomial.IsSplittingField.finiteDimensional ↥XField psi3K43

instance : IsGalois K43 ↥XField :=
  IsGalois.of_separable_splitting_field psi3K43_irreducible.separable

/-- Cauchy's theorem, via INPUT A and `IsGalois.card_aut_eq_finrank`:
`↥XField` has a `K43`-automorphism of order `3`. -/
theorem exists_aut_orderOf_eq_three :
    ∃ σ : ↥XField ≃ₐ[K43] ↥XField, orderOf σ = 3 := by
  have hfact : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hfin : Fintype (↥XField ≃ₐ[K43] ↥XField) := Fintype.ofFinite _
  have h3 : (3 : ℕ) ∣ Fintype.card (↥XField ≃ₐ[K43] ↥XField) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    exact three_dvd_finrank_XField
  exact exists_prime_orderOf_dvd_card 3 h3

/-- The defining subgroup of `M₁` has cardinality `3`. -/
theorem card_zpowers_of_orderOf_eq_three {σ : ↥XField ≃ₐ[K43] ↥XField}
    (hσ : orderOf σ = 3) : Nat.card ↥(Subgroup.zpowers σ) = 3 := by
  rw [Nat.card_zpowers, hσ]

/-- The Galois correspondence for `M₁`: the fixing subgroup of the
fixed field of `⟨σ⟩` is `⟨σ⟩` itself. -/
theorem fixingSubgroup_fixedField_zpowers (σ : ↥XField ≃ₐ[K43] ↥XField) :
    IntermediateField.fixingSubgroup
        (IntermediateField.fixedField (Subgroup.zpowers σ))
      = Subgroup.zpowers σ :=
  IntermediateField.fixingSubgroup_fixedField _

/-- The degree of the top step: `[XField : M₁] = 3`, where
`M₁ = fixedField ⟨σ⟩` inside `↥XField`. -/
theorem finrank_fixedField_zpowers {σ : ↥XField ≃ₐ[K43] ↥XField}
    (hσ : orderOf σ = 3) :
    Module.finrank ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) ↥XField
      = 3 := by
  rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hσ]

theorem psi3mK_natDegree : psi3mK.natDegree = 4 := by
  have h : (psi3m.map (algebraMap ℚ K43)).natDegree = psi3m.natDegree :=
    psi3m_monic.natDegree_map _
  rw [psi3m_natDegree] at h
  exact h

/-- `psi3mK` has four roots in `↥XField` (it splits there). -/
theorem psi3mK_card_aroots : (psi3mK.aroots ↥XField).card = 4 := by
  have hsplits : (psi3mK.map (algebraMap K43 ↥XField)).Splits := by
    have h := IsSplittingField.splits (K := K43) (L := ↥XField) psi3K43
    rw [psi3K43_eq_C_mul_psi3mK, Polynomial.map_mul, Polynomial.map_C] at h
    have hf0 : C ((algebraMap K43 ↥XField) ((algebraMap ℚ K43) 3)) ≠ 0 := by
      simp
    have hg0 : (psi3mK.map (algebraMap K43 ↥XField)) ≠ 0 := by
      rw [Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective K43 ↥XField)]
      exact psi3mK_monic.ne_zero
    exact ((Polynomial.splits_mul hf0 hg0).mp h).2
  have h := hsplits.natDegree_eq_card_roots
  rw [Polynomial.natDegree_map, psi3mK_natDegree] at h
  rw [aroots]
  exact h.symm

/-- The permutation of the `psi3mK`-roots in `↥XField` induced by a
`K43`-automorphism `σ` of `↥XField`. -/
noncomputable def rootPerm (σ : ↥XField ≃ₐ[K43] ↥XField) :
    Equiv.Perm ↥(psi3mK.aroots ↥XField).toFinset where
  toFun x := ⟨σ x.1, by
    have hx := x.2
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have h := Polynomial.aeval_algHom_apply (σ : ↥XField →ₐ[K43] ↥XField) x.1 psi3mK
    rw [hx.2, map_zero] at h
    exact h⟩
  invFun x := ⟨σ.symm x.1, by
    have hx := x.2
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have h := Polynomial.aeval_algHom_apply (σ.symm : ↥XField →ₐ[K43] ↥XField) x.1 psi3mK
    rw [hx.2, map_zero] at h
    exact h⟩
  left_inv x := by
    apply Subtype.ext
    show σ.symm (σ x.1) = x.1
    exact AlgEquiv.symm_apply_apply σ x.1
  right_inv x := by
    apply Subtype.ext
    show σ (σ.symm x.1) = x.1
    exact AlgEquiv.apply_symm_apply σ x.1

theorem rootPerm_apply (σ : ↥XField ≃ₐ[K43] ↥XField)
    (x : ↥(psi3mK.aroots ↥XField).toFinset) : (rootPerm σ x).1 = σ x.1 := rfl

/-- If `orderOf σ = 3`, the induced permutation of the four roots has
order dividing `3`. -/
theorem rootPerm_pow_three (σ : ↥XField ≃ₐ[K43] ↥XField) (hσ : orderOf σ = 3) :
    rootPerm σ ^ 3 = 1 := by
  have h3 : σ ^ 3 = 1 := by
    rw [← hσ]; exact pow_orderOf_eq_one σ
  ext ⟨x, hx⟩
  have e1 : ((rootPerm σ ^ 3) ⟨x, hx⟩).1 = σ (σ (σ x)) := by
    rw [pow_three]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, rootPerm_apply]
  have e2 : σ (σ (σ x)) = (σ ^ 3) x := by
    rw [pow_three, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  have e3 : ((rootPerm σ ^ 3) ⟨x, hx⟩).1 = x := by
    rw [e1, e2, h3]; rfl
  exact congrArg (fun y : ↥XField => (y : Kbar)) e3

/-- The orbit fixed point: an order-`3` automorphism of `↥XField`
fixes one of the four roots of `psi3mK` in `↥XField`. -/
theorem exists_fixed_root (σ : ↥XField ≃ₐ[K43] ↥XField) (hσ : orderOf σ = 3) :
    ∃ x : ↥XField, aeval x psi3mK = 0 ∧ σ x = x := by
  have hcard : Fintype.card ↥(psi3mK.aroots ↥XField).toFinset = 4 := by
    have hnodup : (psi3mK.map (algebraMap K43 ↥XField)).roots.Nodup :=
      Polynomial.nodup_roots
        (psi3mK_irreducible.separable.map (f := algebraMap K43 ↥XField))
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup, psi3mK_card_aroots]
    exact hnodup
  have hfact : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨⟨x, hx⟩, hfix⟩ :=
    Equiv.Perm.exists_fixed_point_of_prime (p := 3) (n := 1)
      (by rw [hcard]; norm_num)
      (by simpa using rootPerm_pow_three σ hσ)
  refine ⟨x, (Polynomial.mem_aroots.mp (Multiset.mem_toFinset.mp hx)).2, ?_⟩
  have := congrArg Subtype.val hfix
  rwa [rootPerm_apply] at this

/-- A root fixed by `σ` lies in the fixed field of `⟨σ⟩`. -/
theorem mem_fixedField_zpowers_of_apply_eq (σ : ↥XField ≃ₐ[K43] ↥XField)
    {x : ↥XField} (hx : σ x = x) :
    x ∈ IntermediateField.fixedField (Subgroup.zpowers σ) := by
  rw [IntermediateField.mem_fixedField_iff]
  intro g hg
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  clear hg
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
      rw [zpow_add σ n 1, zpow_one, AlgEquiv.mul_apply, hx]
      exact ih
  | pred n ih =>
      have hxi : σ⁻¹ x = x := by
        show σ.symm x = x
        rw [AlgEquiv.symm_apply_eq]
        exact hx.symm
      rw [zpow_sub_one, AlgEquiv.mul_apply, hxi]
      exact ih

/-- The fixed root, viewed in `Kbar` along `XField.val`, is a root of
the tree's `Ψ₃`. -/
theorem isRoot_val_of_aeval_eq_zero {x : ↥XField} (hx : aeval x psi3mK = 0) :
    E143KbarCurve.Ψ₃.IsRoot (XField.val x) := by
  have h1 : aeval (XField.val x) psi3mK = 0 := by
    rw [Polynomial.aeval_algHom_apply, hx, map_zero]
  have h2 : (psi3mK.map (algebraMap K43 Kbar)).eval (XField.val x) = 0 := by
    rwa [aeval_def, eval₂_eq_eval_map] at h1
  rw [psi3mK_map_Kbar, eval_mul, eval_C] at h2
  have hc : (algebraMap ℚ Kbar (3 : ℚ)⁻¹) ≠ 0 := by
    simp
  exact (mul_eq_zero.mp h2).resolve_left hc

/-- `M₁`, transported to `Kbar`, lies below `XField`. -/
theorem fixedField_map_val_le_XField (σ : ↥XField ≃ₐ[K43] ↥XField) :
    (IntermediateField.fixedField (Subgroup.zpowers σ)).map XField.val
      ≤ XField := by
  intro z hz
  rw [IntermediateField.mem_map] at hz
  obtain ⟨y, -, rfl⟩ := hz
  exact y.2

/-- The stem field of the fixed root lies below `M₁` in `Kbar`. -/
theorem adjoin_val_le_map_fixedField (σ : ↥XField ≃ₐ[K43] ↥XField)
    {x : ↥XField} (hx : x ∈ IntermediateField.fixedField (Subgroup.zpowers σ)) :
    IntermediateField.adjoin K43 {XField.val x}
      ≤ (IntermediateField.fixedField (Subgroup.zpowers σ)).map XField.val := by
  rw [IntermediateField.adjoin_le_iff]
  exact Set.singleton_subset_iff.mpr ⟨x, hx, rfl⟩

/-- Transport along `XField.val` preserves the `K43`-degree of the
fixed field. -/
theorem finrank_map_val_fixedField (σ : ↥XField ≃ₐ[K43] ↥XField) :
    Module.finrank K43
        ↥((IntermediateField.fixedField (Subgroup.zpowers σ)).map XField.val)
      = Module.finrank K43
        ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) := by
  have hle := fixedField_map_val_le_XField σ
  have hrestr :
      ((IntermediateField.fixedField (Subgroup.zpowers σ)).map XField.val).restrict hle
        = IntermediateField.fixedField (Subgroup.zpowers σ) := by
    ext y
    rw [IntermediateField.mem_restrict, IntermediateField.mem_map]
    constructor
    · rintro ⟨z, hz, hzz⟩
      have hzy : z = y := Subtype.ext hzz
      rwa [hzy] at hz
    · intro hy
      exact ⟨y, hy, rfl⟩
  have hfin : Module.finrank K43
        ↥((IntermediateField.fixedField (Subgroup.zpowers σ)).map XField.val)
      = Module.finrank K43
        ↥(((IntermediateField.fixedField (Subgroup.zpowers σ)).map XField.val).restrict hle) :=
    (IntermediateField.restrictAlgEquiv hle).toLinearEquiv.finrank_eq
  rwa [hrestr] at hfin

/-- **INPUT M₁ — the fixed-field construction.** There is an
intermediate field `M₁` of `Kbar/K43` — the fixed field of an order-`3`
subgroup `⟨σ⟩` of `Gal(↥XField/K43)`, transported along `XField.val` —
and a root `x` of `Ψ₃` with `K43(x) ≤ M₁ ≤ XField` and
`[XField : K43] = 3 * [M₁ : K43]` (the top step has degree `3`:
`finrank ↥(fixedField ⟨σ⟩) ↥XField = 3`). -/
theorem exists_M1_fixedField :
    ∃ (σ : ↥XField ≃ₐ[K43] ↥XField) (M₁ : IntermediateField K43 Kbar) (x : Kbar),
      orderOf σ = 3 ∧
      Nat.card ↥(Subgroup.zpowers σ) = 3 ∧
      IntermediateField.fixingSubgroup
          (IntermediateField.fixedField (Subgroup.zpowers σ))
        = Subgroup.zpowers σ ∧
      Module.finrank ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) ↥XField
        = 3 ∧
      M₁ = (IntermediateField.fixedField (Subgroup.zpowers σ)).map XField.val ∧
      E143KbarCurve.Ψ₃.IsRoot x ∧
      IntermediateField.adjoin K43 {x} ≤ M₁ ∧
      M₁ ≤ XField ∧
      Module.finrank K43 ↥XField = 3 * Module.finrank K43 ↥M₁ := by
  obtain ⟨σ, hσ⟩ := exists_aut_orderOf_eq_three
  obtain ⟨x, hx0, hxfix⟩ := exists_fixed_root σ hσ
  refine ⟨σ, _, XField.val x, hσ, card_zpowers_of_orderOf_eq_three hσ,
    fixingSubgroup_fixedField_zpowers σ, finrank_fixedField_zpowers hσ, rfl,
    isRoot_val_of_aeval_eq_zero hx0,
    adjoin_val_le_map_fixedField σ (mem_fixedField_zpowers_of_apply_eq σ hxfix),
    fixedField_map_val_le_XField σ, ?_⟩
  have htow := Module.finrank_mul_finrank K43
    ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) ↥XField
  rw [finrank_fixedField_zpowers hσ] at htow
  rw [finrank_map_val_fixedField σ, ← htow]
  exact Nat.mul_comm _ _


/-! ### §6 — The assembly: INPUT B′ and `XField ≠ E3Field`

The descent of the NegElementE3 part report, §3, assembled from the
five inputs: INPUT B (`psi3K43_irreducible`, Stage 2), INPUT A
(`three_dvd_finrank_XField`, Stage 3), NORM-EVAL
(`norm_DpolyK43_aeval_gen`, Stage 4), the M₁ construction
(`exists_M1_fixedField`, Stage 5), and INPUT B′ in the form the route
consumes: in the degree-`12 · f` case with `f = 2`, the
`↥S₀`-automorphism group of `↥XField` acts on the three non-fixed
roots as the full permutation group, so a transposition exists
(`inputB'_transposition`); in the case `f = 1` the fields `K43(x*)`
and `M₁` coincide outright. The contradiction in every case is with
INPUT I3 (`r0_not_isSquare`, landed in `BSD_Stage3_NegElement2`). -/

/-- `σ * σ.symm = 1` for a field automorphism (the group operation on
`AlgEquiv` at this pin has no bundled name for this). -/
theorem algEquiv_mul_symm {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) : σ * σ.symm = 1 := by
  ext z
  rw [AlgEquiv.mul_apply, AlgEquiv.apply_symm_apply, AlgEquiv.one_apply]

/-- `σ.symm * σ = 1` for a field automorphism. -/
theorem algEquiv_symm_mul {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) : σ.symm * σ = 1 := by
  ext z
  rw [AlgEquiv.mul_apply, AlgEquiv.symm_apply_apply, AlgEquiv.one_apply]

/-- `rootPerm` sends the identity automorphism to the identity
permutation. -/
theorem rootPerm_one : rootPerm (1 : ↥XField ≃ₐ[K43] ↥XField) = 1 := by
  ext ⟨x, hx⟩
  simp [rootPerm_apply]

/-- `rootPerm` respects multiplication of automorphisms. -/
theorem rootPerm_mul (σ τ : ↥XField ≃ₐ[K43] ↥XField) :
    rootPerm (σ * τ) = rootPerm σ * rootPerm τ := by
  ext ⟨x, hx⟩
  simp only [rootPerm_apply, Equiv.Perm.coe_mul, Function.comp_apply,
    AlgEquiv.mul_apply]

/-- An automorphism of `↥XField` fixing every root of `psi3K43` is
the identity: `↥XField` is generated by those roots (it is the
splitting field of `psi3K43`). -/
theorem algEquiv_eq_one_of_rootPerm_eq_one {σ : ↥XField ≃ₐ[K43] ↥XField}
    (hσ : rootPerm σ = 1) : σ = 1 := by
  have hfix : ∀ z ∈ psi3K43.rootSet ↥XField, σ z = z := by
    intro z hz
    rw [Polynomial.mem_rootSet] at hz
    have hz2 : aeval z psi3mK = 0 := by
      have he : (algebraMap K43 ↥XField) ((algebraMap ℚ K43) 3)
          * aeval z psi3mK = 0 := by
        rw [← Polynomial.aeval_C, ← map_mul, ← psi3K43_eq_C_mul_psi3mK]
        exact hz.2
      exact (mul_eq_zero.mp he).resolve_left (by simp)
    have hmem : z ∈ (psi3mK.aroots ↥XField).toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
      exact ⟨psi3mK_monic.ne_zero, hz2⟩
    have h3 : (rootPerm σ ⟨z, hmem⟩).1 = z := by
      rw [hσ]
      rfl
    rwa [rootPerm_apply] at h3
  apply AlgEquiv.ext
  intro z
  rw [AlgEquiv.one_apply]
  have htop : Algebra.adjoin K43 (psi3K43.rootSet ↥XField) = ⊤ :=
    Polynomial.IsSplittingField.adjoin_rootSet ↥XField psi3K43
  have hz : z ∈ Algebra.adjoin K43 (psi3K43.rootSet ↥XField) := by
    rw [htop]
    trivial
  refine Algebra.adjoin_induction (p := fun w _ => σ w = w) ?_ ?_ ?_ ?_ hz
  · intro w hw
    exact hfix w hw
  · intro r
    exact AlgEquiv.commutes σ r
  · intro x y _ _ hx hy
    rw [map_add, hx, hy]
  · intro x y _ _ hx hy
    rw [map_mul, hx, hy]

/-- The root permutation representation of `Gal(↥XField/K43)` is
faithful. -/
theorem rootPerm_injective : Function.Injective rootPerm := by
  intro σ τ h
  have hinv : rootPerm σ.symm = (rootPerm σ)⁻¹ := by
    have h2 : rootPerm (σ.symm * σ) = 1 := by
      rw [algEquiv_symm_mul]
      exact rootPerm_one
    rw [rootPerm_mul] at h2
    exact eq_inv_of_mul_eq_one_left h2
  have h1 : rootPerm (σ.symm * τ) = 1 := by
    rw [rootPerm_mul, hinv, ← h, inv_mul_cancel]
  have h2 : σ.symm * τ = 1 := algEquiv_eq_one_of_rootPerm_eq_one h1
  have h3 : σ * (σ.symm * τ) = σ * 1 := congrArg (fun e => σ * e) h2
  rw [← mul_assoc, algEquiv_mul_symm, one_mul, mul_one] at h3
  exact h3.symm

/-- `[XField : K43] ≤ 24`: the Galois group injects into the
permutations of the four roots of `ψ₃`. -/
theorem finrank_XField_le : Module.finrank K43 ↥XField ≤ 24 := by
  have h1 : Nat.card (↥XField ≃ₐ[K43] ↥XField) = Module.finrank K43 ↥XField :=
    IsGalois.card_aut_eq_finrank K43 ↥XField
  have h2 : Nat.card (↥XField ≃ₐ[K43] ↥XField)
      ≤ Nat.card (Equiv.Perm ↥(psi3mK.aroots ↥XField).toFinset) :=
    Nat.card_le_card_of_injective rootPerm rootPerm_injective
  have h3 : Nat.card (Equiv.Perm ↥(psi3mK.aroots ↥XField).toFinset) = 24 := by
    have hnodup : (psi3mK.aroots ↥XField).Nodup :=
      Polynomial.nodup_roots (psi3mK_irreducible.separable.map
        (f := algebraMap K43 ↥XField))
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe,
      Multiset.toFinset_card_of_nodup hnodup, psi3mK_card_aroots]
    rfl
  rw [← h1]
  exact h2.trans h3.le

/-- The four roots of `psi3mK` in `↥XField`, enumerated with a chosen
root `r₀` first. -/
theorem exists_root_enumeration {r₀ : ↥XField} (hr₀ : aeval r₀ psi3mK = 0) :
    ∃ r₁ r₂ r₃ : ↥XField,
      r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r₀ ≠ r₃ ∧ r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      (psi3mK.aroots ↥XField).toFinset = {r₀, r₁, r₂, r₃} ∧
      aeval r₁ psi3mK = 0 ∧ aeval r₂ psi3mK = 0 ∧ aeval r₃ psi3mK = 0 := by
  have hnodup : (psi3mK.aroots ↥XField).Nodup :=
    Polynomial.nodup_roots (psi3mK_irreducible.separable.map
      (f := algebraMap K43 ↥XField))
  have hcard : ((psi3mK.aroots ↥XField).toFinset).card = 4 := by
    rw [Multiset.toFinset_card_of_nodup hnodup, psi3mK_card_aroots]
  have hr₀mem : r₀ ∈ (psi3mK.aroots ↥XField).toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    exact ⟨psi3mK_monic.ne_zero, hr₀⟩
  have hT : ((psi3mK.aroots ↥XField).toFinset.erase r₀).card = 3 := by
    rw [Finset.card_erase_of_mem hr₀mem, hcard]
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hT
  have hfin : (psi3mK.aroots ↥XField).toFinset = {r₀, r₁, r₂, r₃} := by
    conv_lhs => rw [← Finset.insert_erase hr₀mem, hTeq]
  have hmem : ∀ z ∈ (psi3mK.aroots ↥XField).toFinset, aeval z psi3mK = 0 := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hz
    exact hz.2
  have hne : ∀ z ∈ (psi3mK.aroots ↥XField).toFinset.erase r₀, z ≠ r₀ := by
    intro z hz
    exact (Finset.mem_erase.mp hz).1
  have hm1 : r₁ ∈ (psi3mK.aroots ↥XField).toFinset.erase r₀ := by
    rw [hTeq]; simp
  have hm2 : r₂ ∈ (psi3mK.aroots ↥XField).toFinset.erase r₀ := by
    rw [hTeq]; simp
  have hm3 : r₃ ∈ (psi3mK.aroots ↥XField).toFinset.erase r₀ := by
    rw [hTeq]; simp
  refine ⟨r₁, r₂, r₃, (hne r₁ hm1).symm, (hne r₂ hm2).symm,
    (hne r₃ hm3).symm, h12, h13, h23, hfin, ?_, ?_, ?_⟩
  · exact hmem r₁ (by rw [hfin]; simp)
  · exact hmem r₂ (by rw [hfin]; simp)
  · exact hmem r₃ (by rw [hfin]; simp)

/-- `Ψ₃` as the product of its four linear factors over `Kbar`. -/
theorem psi3_eq_C_mul_prod {x b c d : Kbar}
    (hroots : E143KbarCurve.Ψ₃.roots = ({x, b, c, d} : Finset Kbar).val)
    (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    E143KbarCurve.Ψ₃
      = C (3 : Kbar) * ((X - C x) * (X - C b) * (X - C c) * (X - C d)) := by
  have hval : ({x, b, c, d} : Finset Kbar).val
      = x ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 := by
    rw [Finset.insert_val_of_notMem (by simp [hxb, hxc, hxd]),
      Finset.insert_val_of_notMem (by simp [hbc, hbd]),
      Finset.insert_val_of_notMem (by simp [hcd])]
    rfl
  have hlc : E143KbarCurve.Ψ₃.leadingCoeff = 3 := by
    rw [leadingCoeff, Psi3_natDegree, Psi3_coeff 4, psi3Q_coeff_four]
    simp
  have h := Psi3_splits.eq_prod_roots
  rw [hlc, hroots, hval] at h
  rw [h]
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
    Multiset.prod_zero, mul_one]
  ring

/-- Viète's relations for the four roots of `Ψ₃` in `Kbar`. -/
theorem psi3_vieta {x b c d : Kbar}
    (hroots : E143KbarCurve.Ψ₃.roots = ({x, b, c, d} : Finset Kbar).val)
    (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    x + b + c + d = (4 : Kbar) / 3
    ∧ x * b + x * c + x * d + b * c + b * d + c * d = (-2 : Kbar)
    ∧ x * b * c + x * b * d + x * c * d + b * c * d = (7 : Kbar)
    ∧ x * b * c * d = (2 : Kbar) := by
  have hfact := psi3_eq_C_mul_prod hroots hxb hxc hxd hbc hbd hcd
  have hexp : (X - C x) * (X - C b) * (X - C c) * (X - C d)
      = X ^ 4 - C (x + b + c + d) * X ^ 3
        + C (x * b + x * c + x * d + b * c + b * d + c * d) * X ^ 2
        - C (x * b * c + x * b * d + x * c * d + b * c * d) * X
        + C (x * b * c * d) := by
    simp only [C_add, C_mul]
    ring
  have hc3 := congrArg (fun q : Kbar[X] => q.coeff 3) hfact
  rw [Psi3_coeff 3, psi3Q_coeff_three, hexp] at hc3
  have hvalm4 : algebraMap ℚ Kbar (-4 : ℚ) = (-4 : Kbar) := by simp
  rw [hvalm4] at hc3
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C]
    at hc3
  norm_num at hc3
  have he1 : x + b + c + d = (4 : Kbar) / 3 := by
    linear_combination hc3 / 3
  have hc2 := congrArg (fun q : Kbar[X] => q.coeff 2) hfact
  rw [Psi3_coeff 2, psi3Q_coeff_two, hexp] at hc2
  have hvalm6 : algebraMap ℚ Kbar (-6 : ℚ) = (-6 : Kbar) := by simp
  rw [hvalm6] at hc2
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C]
    at hc2
  norm_num at hc2
  have he2 : x * b + x * c + x * d + b * c + b * d + c * d
      = (-2 : Kbar) := by
    linear_combination -hc2 / 3
  have hc1 := congrArg (fun q : Kbar[X] => q.coeff 1) hfact
  rw [Psi3_coeff 1, psi3Q_coeff_one, hexp] at hc1
  have hvalm21 : algebraMap ℚ Kbar (-21 : ℚ) = (-21 : Kbar) := by simp
  rw [hvalm21] at hc1
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C]
    at hc1
  norm_num at hc1
  have he3 : x * b * c + x * b * d + x * c * d + b * c * d
      = (7 : Kbar) := by
    linear_combination hc1 / 3
  have hc0 := congrArg (fun q : Kbar[X] => q.coeff 0) hfact
  rw [Psi3_coeff 0, psi3Q_coeff_zero, hexp] at hc0
  have hval6 : algebraMap ℚ Kbar (6 : ℚ) = (6 : Kbar) := by simp
  rw [hval6] at hc0
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C]
    at hc0
  norm_num at hc0
  have he4 : x * b * c * d = (2 : Kbar) := by
    linear_combination -hc0 / 3
  exact ⟨he1, he2, he3, he4⟩

/-- The squared Vandermonde product of the four roots of `Ψ₃` is the
discriminant value `-3455881 / 27` (the same rational as INPUT I3):
the formal discriminant identity in the elementary symmetric
functions, evaluated by Viète. -/
theorem vandermonde_sq {x b c d : Kbar}
    (he1 : x + b + c + d = (4 : Kbar) / 3)
    (he2 : x * b + x * c + x * d + b * c + b * d + c * d = (-2 : Kbar))
    (he3 : x * b * c + x * b * d + x * c * d + b * c * d = (7 : Kbar))
    (he4 : x * b * c * d = (2 : Kbar)) :
    ((x - b) * (x - c) * (x - d) * ((b - c) * (b - d) * (c - d))) ^ 2
      = algebraMap ℚ Kbar (-3455881 / 27) := by
  have hF : ((x - b) * (x - c) * (x - d) * ((b - c) * (b - d) * (c - d))) ^ 2
      = -27 * (x + b + c + d) ^ 4 * (x * b * c * d) ^ 2
        + 18 * (x + b + c + d) ^ 3
            * (x * b + x * c + x * d + b * c + b * d + c * d)
            * (x * b * c + x * b * d + x * c * d + b * c * d) * (x * b * c * d)
        - 4 * (x + b + c + d) ^ 3
            * (x * b * c + x * b * d + x * c * d + b * c * d) ^ 3
        - 4 * (x + b + c + d) ^ 2
            * (x * b + x * c + x * d + b * c + b * d + c * d) ^ 3 * (x * b * c * d)
        + (x + b + c + d) ^ 2
            * (x * b + x * c + x * d + b * c + b * d + c * d) ^ 2
            * (x * b * c + x * b * d + x * c * d + b * c * d) ^ 2
        + 144 * (x + b + c + d) ^ 2
            * (x * b + x * c + x * d + b * c + b * d + c * d) * (x * b * c * d) ^ 2
        - 6 * (x + b + c + d) ^ 2
            * (x * b * c + x * b * d + x * c * d + b * c * d) ^ 2 * (x * b * c * d)
        - 80 * (x + b + c + d)
            * (x * b + x * c + x * d + b * c + b * d + c * d) ^ 2
            * (x * b * c + x * b * d + x * c * d + b * c * d) * (x * b * c * d)
        + 18 * (x + b + c + d)
            * (x * b + x * c + x * d + b * c + b * d + c * d)
            * (x * b * c + x * b * d + x * c * d + b * c * d) ^ 3
        - 192 * (x + b + c + d)
            * (x * b * c + x * b * d + x * c * d + b * c * d) * (x * b * c * d) ^ 2
        + 16 * (x * b + x * c + x * d + b * c + b * d + c * d) ^ 4 * (x * b * c * d)
        - 4 * (x * b + x * c + x * d + b * c + b * d + c * d) ^ 3
            * (x * b * c + x * b * d + x * c * d + b * c * d) ^ 2
        - 128 * (x * b + x * c + x * d + b * c + b * d + c * d) ^ 2
            * (x * b * c * d) ^ 2
        + 144 * (x * b + x * c + x * d + b * c + b * d + c * d)
            * (x * b * c + x * b * d + x * c * d + b * c * d) ^ 2 * (x * b * c * d)
        - 27 * (x * b * c + x * b * d + x * c * d + b * c * d) ^ 4
        + 256 * (x * b * c * d) ^ 3 := by ring
  rw [hF, he1, he2, he3, he4]
  have hval : algebraMap ℚ Kbar (-3455881 / 27 : ℚ) = (-3455881 : Kbar) / 27 := by
    simp [map_div₀]
  rw [hval]
  norm_num

/-- The derivative of `Ψ₃` at a root is `3` times the product of the
differences with the other roots. -/
theorem psi3_derivative_eval {x b c d : Kbar}
    (hroots : E143KbarCurve.Ψ₃.roots = ({x, b, c, d} : Finset Kbar).val)
    (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (r : Kbar) (hr : r ∈ ({x, b, c, d} : Finset Kbar)) :
    (E143KbarCurve.Ψ₃.derivative).eval r
      = 3 * ∏ s ∈ ({x, b, c, d} : Finset Kbar).erase r, (r - s) := by
  have hfact := psi3_eq_C_mul_prod hroots hxb hxc hxd hbc hbd hcd
  have herase_x : ({x, b, c, d} : Finset Kbar).erase x = {b, c, d} :=
    Finset.erase_insert (by simp [hxb, hxc, hxd])
  have herase_b : ({x, b, c, d} : Finset Kbar).erase b = {x, c, d} := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hyb, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd rfl hyb
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hxb, Or.inl rfl⟩
      · exact ⟨hbc.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hbd.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  have herase_c : ({x, b, c, d} : Finset Kbar).erase c = {x, b, d} := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hyc, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hyc
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hxc, Or.inl rfl⟩
      · exact ⟨hbc, Or.inr (Or.inl rfl)⟩
      · exact ⟨hcd.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  have herase_d : ({x, b, c, d} : Finset Kbar).erase d = {x, b, c} := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hyd, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hyd
    · rintro (rfl | rfl | rfl)
      · exact ⟨hxd, Or.inl rfl⟩
      · exact ⟨hbd, Or.inr (Or.inl rfl)⟩
      · exact ⟨hcd, Or.inr (Or.inr (Or.inl rfl))⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h | h | h | h
  · rw [h, herase_x]
    have e1 : (E143KbarCurve.Ψ₃.derivative).eval x
        = 3 * ((x - b) * (x - c) * (x - d)) := by
      rw [hfact]
      simp [derivative_C_mul, derivative_mul, derivative_X_sub_C]
    rw [e1]
    congr 1
    rw [Finset.prod_insert (by simp [hbc, hbd]),
      Finset.prod_insert (by simp [hcd]), Finset.prod_singleton]
    ring
  · rw [h, herase_b]
    have e1 : (E143KbarCurve.Ψ₃.derivative).eval b
        = 3 * ((b - x) * (b - c) * (b - d)) := by
      rw [hfact]
      simp [derivative_C_mul, derivative_mul, derivative_X_sub_C]
    rw [e1]
    congr 1
    rw [Finset.prod_insert (by simp [hxc, hxd]),
      Finset.prod_insert (by simp [hcd]), Finset.prod_singleton]
    ring
  · rw [h, herase_c]
    have e1 : (E143KbarCurve.Ψ₃.derivative).eval c
        = 3 * ((c - x) * (c - b) * (c - d)) := by
      rw [hfact]
      simp [derivative_C_mul, derivative_mul, derivative_X_sub_C]
    rw [e1]
    congr 1
    rw [Finset.prod_insert (by simp [hxb, hxd]),
      Finset.prod_insert (by simp [hbd]), Finset.prod_singleton]
    ring
  · rw [h, herase_d]
    have e1 : (E143KbarCurve.Ψ₃.derivative).eval d
        = 3 * ((d - x) * (d - b) * (d - c)) := by
      rw [hfact]
      simp [derivative_C_mul, derivative_mul, derivative_X_sub_C]
    rw [e1]
    congr 1
    rw [Finset.prod_insert (by simp [hxb, hxc]),
      Finset.prod_insert (by simp [hbc]), Finset.prod_singleton]
    ring

/-- INPUT B′ in the consumed form (§3): over a stem subfield S₀ of finrank 6 in
XField, some S₀-automorphism swaps two of the ψ₃-roots and fixes the third. -/
theorem inputB'_transposition
    (S₀ : IntermediateField K43 ↥XField)
    {r₀ r₁ r₂ r₃ : ↥XField}
    (hr₀ : aeval r₀ psi3mK = 0) (hr₁ : aeval r₁ psi3mK = 0)
    (hr₂ : aeval r₂ psi3mK = 0) (hr₃ : aeval r₃ psi3mK = 0)
    (h₀₁ : r₀ ≠ r₁) (h₀₂ : r₀ ≠ r₂) (h₀₃ : r₀ ≠ r₃)
    (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃) (h₂₃ : r₂ ≠ r₃)
    (hfin : (psi3mK.aroots ↥XField).toFinset = {r₀, r₁, r₂, r₃})
    (hr₀S : r₀ ∈ S₀)
    (h6 : Module.finrank ↥S₀ ↥XField = 6) :
    ∃ τ : ↥XField ≃ₐ[↥S₀] ↥XField, τ r₁ = r₂ ∧ τ r₂ = r₁ ∧ τ r₃ = r₃ := by
  have hrootmem : ∀ z ∈ ({r₀, r₁, r₂, r₃} : Finset ↥XField), aeval z psi3mK = 0 := by
    intro z hz
    have hz2 : z ∈ (psi3mK.aroots ↥XField).toFinset := hfin ▸ hz
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hz2
    exact hz2.2
  have hτfix : ∀ τ : ↥XField ≃ₐ[↥S₀] ↥XField, τ r₀ = r₀ := by
    intro τ
    have h := AlgEquiv.commutes τ (⟨r₀, hr₀S⟩ : ↥S₀)
    rwa [IntermediateField.algebraMap_apply] at h
  have hτ₀ : ∀ (τ : ↥XField ≃ₐ[↥S₀] ↥XField) (z : ↥XField),
      (τ.restrictScalars K43) z = τ z := fun τ z => rfl
  have hperm : ∀ (τ : ↥XField ≃ₐ[↥S₀] ↥XField) (z : ↥XField),
      z ∈ ({r₁, r₂, r₃} : Finset ↥XField) →
      τ z ∈ ({r₁, r₂, r₃} : Finset ↥XField) := by
    intro τ z hz
    have hzroot : aeval z psi3mK = 0 := by
      apply hrootmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      tauto
    have hroot : aeval (τ z) psi3mK = 0 := by
      have h : aeval ((τ.restrictScalars K43) z) psi3mK = 0 := by
        rw [Polynomial.aeval_algHom_apply, hzroot, map_zero]
      rwa [hτ₀] at h
    have hmem4 : τ z ∈ ({r₀, r₁, r₂, r₃} : Finset ↥XField) := by
      rw [← hfin, Multiset.mem_toFinset, Polynomial.mem_aroots]
      exact ⟨psi3mK_monic.ne_zero, hroot⟩
    have hne : τ z ≠ r₀ := by
      intro hcon
      have h2 : τ.symm (τ z) = τ.symm r₀ := congrArg τ.symm hcon
      have hσfix' : τ.symm r₀ = r₀ := by
        have h3 : τ.symm (τ r₀) = r₀ := AlgEquiv.symm_apply_apply τ r₀
        rwa [hτfix τ] at h3
      rw [AlgEquiv.symm_apply_apply, hσfix'] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h <;> rw [h] at h2
      · exact h₀₁ h2.symm
      · exact h₀₂ h2.symm
      · exact h₀₃ h2.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem4 ⊢
    rcases hmem4 with h | h | h | h
    · exact absurd h hne
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  let ρ : (↥XField ≃ₐ[↥S₀] ↥XField) → Equiv.Perm ↥({r₁, r₂, r₃} : Finset ↥XField) :=
    fun τ => {
      toFun := fun y => ⟨τ y.1, hperm τ y.1 y.2⟩
      invFun := fun y => ⟨τ.symm y.1, hperm τ.symm y.1 y.2⟩
      left_inv := fun y => Subtype.ext (AlgEquiv.symm_apply_apply τ y.1)
      right_inv := fun y => Subtype.ext (AlgEquiv.apply_symm_apply τ y.1) }
  have hρ_apply : ∀ (τ : ↥XField ≃ₐ[↥S₀] ↥XField)
      (y : ↥({r₁, r₂, r₃} : Finset ↥XField)), (ρ τ y).1 = τ y.1 := fun τ y => rfl
  have hρ_mul : ∀ τ₁ τ₂ : ↥XField ≃ₐ[↥S₀] ↥XField, ρ (τ₁ * τ₂) = ρ τ₁ * ρ τ₂ := by
    intro τ₁ τ₂
    ext ⟨y, hy⟩
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hρ_apply, hρ_apply, hρ_apply, AlgEquiv.mul_apply]
  have hρ_one : ρ 1 = 1 := by
    ext ⟨y, hy⟩
    simp only [hρ_apply, AlgEquiv.one_apply, Equiv.Perm.coe_one, id_eq]
  have hker : ∀ τ : ↥XField ≃ₐ[↥S₀] ↥XField, ρ τ = 1 → τ = 1 := by
    intro τ hτ
    have hfix3 : ∀ z ∈ ({r₁, r₂, r₃} : Finset ↥XField), τ z = z := by
      intro z hz
      have h := congrArg Subtype.val (DFunLike.congr_fun hτ ⟨z, hz⟩)
      simp only [Equiv.Perm.coe_one, id_eq] at h
      rwa [hρ_apply] at h
    have hrp : rootPerm (τ.restrictScalars K43) = 1 := by
      apply Equiv.Perm.ext
      intro ⟨z, hz⟩
      apply Subtype.ext
      show (τ.restrictScalars K43) z = z
      rw [hτ₀]
      have hz4 : z ∈ ({r₀, r₁, r₂, r₃} : Finset ↥XField) := by
        rw [← hfin]
        exact hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
      rcases hz4 with h | h | h | h
      · rw [h]; exact hτfix τ
      · exact hfix3 z (by simp [h])
      · exact hfix3 z (by simp [h])
      · exact hfix3 z (by simp [h])
    have hτ₀1 : τ.restrictScalars K43 = 1 :=
      algEquiv_eq_one_of_rootPerm_eq_one hrp
    apply AlgEquiv.ext
    intro z
    rw [AlgEquiv.one_apply, ← hτ₀ τ z, hτ₀1, AlgEquiv.one_apply]
  have hρinj : Function.Injective ρ := by
    intro τ₁ τ₂ h
    have h1 : ρ (τ₁.symm * τ₂) = 1 := by
      rw [hρ_mul, ← h, ← hρ_mul, algEquiv_symm_mul, hρ_one]
    have h2 : τ₁.symm * τ₂ = 1 := hker _ h1
    have h3 : τ₁ = τ₂ := by
      have h4 := congrArg (fun υ => τ₁ * υ) h2
      rw [← mul_assoc, algEquiv_mul_symm, one_mul, mul_one] at h4
      exact h4.symm
    exact h3
  have hcardGal : Fintype.card (↥XField ≃ₐ[↥S₀] ↥XField) = 6 := by
    have h : Nat.card (↥XField ≃ₐ[↥S₀] ↥XField) = Module.finrank ↥S₀ ↥XField :=
      IsGalois.card_aut_eq_finrank ↥S₀ ↥XField
    rw [Nat.card_eq_fintype_card] at h
    rw [h, h6]
  have hcardPerm : Fintype.card (Equiv.Perm ↥({r₁, r₂, r₃} : Finset ↥XField)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_coe,
      Finset.card_eq_three.mpr ⟨r₁, r₂, r₃, h₁₂, h₁₃, h₂₃, rfl⟩]
    rfl
  have hsurj : Function.Surjective ρ := by
    have himg : Finset.image ρ Finset.univ = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injective _ hρinj, Finset.card_univ,
        hcardGal, hcardPerm]
    intro π
    have hπ : π ∈ Finset.image ρ Finset.univ := himg.symm ▸ Finset.mem_univ π
    obtain ⟨τ, -, hτ⟩ := Finset.mem_image.mp hπ
    exact ⟨τ, hτ⟩
  obtain ⟨τ, hτ⟩ := hsurj (Equiv.swap ⟨r₁, by simp⟩ ⟨r₂, by simp⟩)
  refine ⟨τ, ?_, ?_, ?_⟩
  · have h := congrArg Subtype.val (DFunLike.congr_fun hτ ⟨r₁, by simp⟩)
    rw [hρ_apply, Equiv.swap_apply_left] at h
    exact h
  · have h := congrArg Subtype.val (DFunLike.congr_fun hτ ⟨r₂, by simp⟩)
    rw [hρ_apply, Equiv.swap_apply_right] at h
    exact h
  · have h := congrArg Subtype.val (DFunLike.congr_fun hτ ⟨r₃, by simp⟩)
    have hne₁ : (⟨r₃, by simp⟩ : ↥({r₁, r₂, r₃} : Finset ↥XField)) ≠ ⟨r₁, by simp⟩ :=
      fun hcon => h₁₃ (congrArg Subtype.val hcon).symm
    have hne₂ : (⟨r₃, by simp⟩ : ↥({r₁, r₂, r₃} : Finset ↥XField)) ≠ ⟨r₂, by simp⟩ :=
      fun hcon => h₂₃ (congrArg Subtype.val hcon).symm
    rw [hρ_apply, Equiv.swap_apply_of_ne_of_ne hne₁ hne₂] at h
    exact h


/-- Bridge: membership in the fixed field of `⟨σ⟩` inside `↥XField` is
membership of the value in the transported field `M₁`'s preimage. -/
theorem fixedField_mem_iff_map_mem (σ : ↥XField ≃ₐ[K43] ↥XField) (y : ↥XField) :
    y ∈ IntermediateField.fixedField (Subgroup.zpowers σ) ↔
    (y : Kbar) ∈ (IntermediateField.fixedField (Subgroup.zpowers σ)).map XField.val := by
  rw [IntermediateField.mem_map]
  constructor
  · intro hy
    exact ⟨y, hy, rfl⟩
  · rintro ⟨z, hz, hzy⟩
    have h : z = y := Subtype.ext hzy
    rwa [h] at hz

/-- Restricting an intermediate field to a larger one and mapping back
along the larger field's valuation is the identity. -/
theorem restrict_map_val_eq {E F : IntermediateField K43 Kbar} (h : E ≤ F) :
    (E.restrict h).map F.val = E := by
  ext z
  rw [IntermediateField.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (IntermediateField.mem_restrict _ _).mp hy
  · intro hz
    exact ⟨⟨z, h hz⟩, (IntermediateField.mem_restrict _ _).mpr hz, rfl⟩

/-- The derivative of `Ψ₃` at each of its four roots, in factored form. -/
theorem psi3_derivative_eval_explicit {x b c d : Kbar}
    (hroots : E143KbarCurve.Ψ₃.roots = ({x, b, c, d} : Finset Kbar).val)
    (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (E143KbarCurve.Ψ₃.derivative).eval x = 3 * ((x - b) * (x - c) * (x - d)) ∧
    (E143KbarCurve.Ψ₃.derivative).eval b = 3 * ((b - x) * (b - c) * (b - d)) ∧
    (E143KbarCurve.Ψ₃.derivative).eval c = 3 * ((c - x) * (c - b) * (c - d)) ∧
    (E143KbarCurve.Ψ₃.derivative).eval d = 3 * ((d - x) * (d - b) * (d - c)) := by
  have hfact := psi3_eq_C_mul_prod hroots hxb hxc hxd hbc hbd hcd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfact]
    simp [Polynomial.derivative_C_mul, Polynomial.derivative_mul,
      Polynomial.derivative_X_sub_C]
  · rw [hfact]
    simp [Polynomial.derivative_C_mul, Polynomial.derivative_mul,
      Polynomial.derivative_X_sub_C]
  · rw [hfact]
    simp [Polynomial.derivative_C_mul, Polynomial.derivative_mul,
      Polynomial.derivative_X_sub_C]
  · rw [hfact]
    simp [Polynomial.derivative_C_mul, Polynomial.derivative_mul,
      Polynomial.derivative_X_sub_C]

set_option maxHeartbeats 0 in set_option synthInstance.maxHeartbeats 0 in
/-- **HEADLINE (INPUTS A + B + B′ + NORM-EVAL + M₁):** the `x`-coordinate
field of `E[3]` is strictly smaller than the full `E[3]` division field. -/
theorem xfield_ne_e3field : XField ≠ E3Field := by
  intro hEq
  obtain ⟨σ, M₁, _x₀, hσ3, _hcard, _hfix, hfin3, hM₁def, _hx₀root, _hadjoin₀,
    hM₁le, _htower3⟩ := exists_M1_fixedField
  obtain ⟨r₀, hr₀aeval, hr₀fix⟩ := exists_fixed_root σ hσ3
  obtain ⟨r₁, r₂, r₃, h₀₁, h₀₂, h₀₃, h₁₂, h₁₃, h₂₃, hfin, hr₁aeval, hr₂aeval,
    hr₃aeval⟩ := exists_root_enumeration hr₀aeval
  -- Kbar values of the four roots and their distinctness
  have hxroot : E143KbarCurve.Ψ₃.IsRoot (XField.val r₀) :=
    isRoot_val_of_aeval_eq_zero hr₀aeval
  have hr₁root : E143KbarCurve.Ψ₃.IsRoot (XField.val r₁) :=
    isRoot_val_of_aeval_eq_zero hr₁aeval
  have hr₂root : E143KbarCurve.Ψ₃.IsRoot (XField.val r₂) :=
    isRoot_val_of_aeval_eq_zero hr₂aeval
  have hr₃root : E143KbarCurve.Ψ₃.IsRoot (XField.val r₃) :=
    isRoot_val_of_aeval_eq_zero hr₃aeval
  have h₀₁' : XField.val r₀ ≠ XField.val r₁ := fun h => h₀₁ (Subtype.ext h)
  have h₀₂' : XField.val r₀ ≠ XField.val r₂ := fun h => h₀₂ (Subtype.ext h)
  have h₀₃' : XField.val r₀ ≠ XField.val r₃ := fun h => h₀₃ (Subtype.ext h)
  have h₁₂' : XField.val r₁ ≠ XField.val r₂ := fun h => h₁₂ (Subtype.ext h)
  have h₁₃' : XField.val r₁ ≠ XField.val r₃ := fun h => h₁₃ (Subtype.ext h)
  have h₂₃' : XField.val r₂ ≠ XField.val r₃ := fun h => h₂₃ (Subtype.ext h)
  have htofin : ({XField.val r₀, XField.val r₁, XField.val r₂, XField.val r₃} :
        Finset Kbar) = E143KbarCurve.Ψ₃.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rw [Multiset.mem_toFinset, Polynomial.mem_roots Psi3_ne_zero]
      rcases hr with rfl | rfl | rfl | rfl
      · exact hxroot
      · exact hr₁root
      · exact hr₂root
      · exact hr₃root
    · rw [Multiset.toFinset_card_of_nodup Psi3_nodup_roots, Psi3_card_roots,
        Finset.card_eq_four.mpr ⟨XField.val r₀, XField.val r₁, XField.val r₂,
          XField.val r₃, h₀₁', h₀₂', h₀₃', h₁₂', h₁₃', h₂₃', rfl⟩]
  have hrootsK : E143KbarCurve.Ψ₃.roots
      = ({XField.val r₀, XField.val r₁, XField.val r₂, XField.val r₃} :
          Finset Kbar).val := by
    have h1 : E143KbarCurve.Ψ₃.roots.toFinset.val
        = E143KbarCurve.Ψ₃.roots := by
      rw [Multiset.toFinset_val, Psi3_nodup_roots.dedup]
    rw [← h1, htofin]
  obtain ⟨he1, he2, he3, he4⟩ :=
    psi3_vieta hrootsK h₀₁' h₀₂' h₀₃' h₁₂' h₁₃' h₂₃'
  have hV2 := vandermonde_sq he1 he2 he3 he4
  have hΔ0 : algebraMap ℚ K43 (-3455881 / 27) ≠ 0 := by
    intro hcon
    have h2 : (-3455881 / 27 : ℚ) = 0 :=
      (FaithfulSMul.algebraMap_injective ℚ K43) (by rw [hcon, map_zero])
    norm_num at h2
  have h3K : (3 : Kbar) ≠ 0 := by
    have e : algebraMap ℚ Kbar (3 : ℚ) = (3 : Kbar) := map_ofNat _ _
    rw [← e]
    intro hcon
    have h : (3 : ℚ) = 0 :=
      (FaithfulSMul.algebraMap_injective ℚ Kbar) (by rw [hcon, map_zero])
    norm_num at h
  -- the stem field S = K43(x*) and its basic facts
  have hfinS : Module.finrank K43
      ↥(IntermediateField.adjoin K43 {XField.val r₀}) = 4 := by
    rw [IntermediateField.adjoin.finrank (isIntegral_of_psi3_isRoot hxroot),
      minpoly_eq_psi3mK_of_isRoot hxroot, psi3mK_natDegree]
  have hnorm : Algebra.norm K43
      (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀)) DpolyK43)
      = algebraMap ℚ K43 (-3455881 / 27) :=
    norm_DpolyK43_aeval_gen hxroot
  have hdScoe : ((aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
        DpolyK43 : ↥(IntermediateField.adjoin K43 {XField.val r₀})) : Kbar)
      = DpolyKbar.eval (XField.val r₀) := by
    have hg : (IntermediateField.adjoin K43 {XField.val r₀}).val
        (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀)) = XField.val r₀ :=
      rfl
    have e := Polynomial.aeval_algHom_apply
      (IntermediateField.adjoin K43 {XField.val r₀}).val
      (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀)) DpolyK43
    rw [hg, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      DpolyK43_map_Kbar] at e
    exact e.symm
  have hadjS : IntermediateField.adjoin K43 {XField.val r₀} ≤ M₁ := by
    rw [hM₁def]
    exact adjoin_val_le_map_fixedField σ
      (mem_fixedField_zpowers_of_apply_eq σ hr₀fix)
  have hdS : DpolyKbar.eval (XField.val r₀)
      ∈ IntermediateField.adjoin K43 {XField.val r₀} := by
    rw [← hdScoe]
    exact (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
      DpolyK43).2
  have hdM : DpolyKbar.eval (XField.val r₀) ∈ M₁ := hadjS hdS
  have hDv0 : DpolyKbar.eval (XField.val r₀) ≠ 0 := by
    intro hcon
    have h0 : (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
        DpolyK43 : ↥(IntermediateField.adjoin K43 {XField.val r₀})) = 0 := by
      apply Subtype.ext
      rw [hdScoe, hcon]
      rfl
    have h2 : Algebra.norm K43
        (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
          DpolyK43) = 0 := by
      rw [h0]
      exact Algebra.norm_zero
    rw [hnorm] at h2
    exact hΔ0 h2
  -- the derivative element uS of the stem field and its norm
  have hderivmap : (psi3mK.derivative).map (algebraMap K43 Kbar)
      = C (algebraMap ℚ Kbar (3 : ℚ)⁻¹) * E143KbarCurve.Ψ₃.derivative := by
    rw [← Polynomial.derivative_map, psi3mK_map_Kbar,
      Polynomial.derivative_C_mul]
  have hgx : ((psi3mK.derivative).map (algebraMap K43 Kbar)).eval (XField.val r₀)
      = (XField.val r₀ - XField.val r₁) * (XField.val r₀ - XField.val r₂)
        * (XField.val r₀ - XField.val r₃) := by
    have e1 := (psi3_derivative_eval_explicit hrootsK h₀₁' h₀₂' h₀₃' h₁₂'
      h₁₃' h₂₃').1
    have hcinv : algebraMap ℚ Kbar (3 : ℚ)⁻¹ = (3 : Kbar)⁻¹ := by simp
    rw [hderivmap, Polynomial.eval_mul, Polynomial.eval_C, e1, hcinv,
      ← mul_assoc, inv_mul_cancel₀ h3K, one_mul]
  have hgb : ((psi3mK.derivative).map (algebraMap K43 Kbar)).eval (XField.val r₁)
      = (XField.val r₁ - XField.val r₀) * (XField.val r₁ - XField.val r₂)
        * (XField.val r₁ - XField.val r₃) := by
    have e1 := (psi3_derivative_eval_explicit hrootsK h₀₁' h₀₂' h₀₃' h₁₂'
      h₁₃' h₂₃').2.1
    have hcinv : algebraMap ℚ Kbar (3 : ℚ)⁻¹ = (3 : Kbar)⁻¹ := by simp
    rw [hderivmap, Polynomial.eval_mul, Polynomial.eval_C, e1, hcinv,
      ← mul_assoc, inv_mul_cancel₀ h3K, one_mul]
  have hgc : ((psi3mK.derivative).map (algebraMap K43 Kbar)).eval (XField.val r₂)
      = (XField.val r₂ - XField.val r₀) * (XField.val r₂ - XField.val r₁)
        * (XField.val r₂ - XField.val r₃) := by
    have e1 := (psi3_derivative_eval_explicit hrootsK h₀₁' h₀₂' h₀₃' h₁₂'
      h₁₃' h₂₃').2.2.1
    have hcinv : algebraMap ℚ Kbar (3 : ℚ)⁻¹ = (3 : Kbar)⁻¹ := by simp
    rw [hderivmap, Polynomial.eval_mul, Polynomial.eval_C, e1, hcinv,
      ← mul_assoc, inv_mul_cancel₀ h3K, one_mul]
  have hgd : ((psi3mK.derivative).map (algebraMap K43 Kbar)).eval (XField.val r₃)
      = (XField.val r₃ - XField.val r₀) * (XField.val r₃ - XField.val r₁)
        * (XField.val r₃ - XField.val r₂) := by
    have e1 := (psi3_derivative_eval_explicit hrootsK h₀₁' h₀₂' h₀₃' h₁₂'
      h₁₃' h₂₃').2.2.2
    have hcinv : algebraMap ℚ Kbar (3 : ℚ)⁻¹ = (3 : Kbar)⁻¹ := by simp
    rw [hderivmap, Polynomial.eval_mul, Polynomial.eval_C, e1, hcinv,
      ← mul_assoc, inv_mul_cancel₀ h3K, one_mul]
  have huScoe : ((aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
        psi3mK.derivative
        : ↥(IntermediateField.adjoin K43 {XField.val r₀})) : Kbar)
      = (XField.val r₀ - XField.val r₁) * (XField.val r₀ - XField.val r₂)
        * (XField.val r₀ - XField.val r₃) := by
    have hg : (IntermediateField.adjoin K43 {XField.val r₀}).val
        (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀)) = XField.val r₀ :=
      rfl
    have e := Polynomial.aeval_algHom_apply
      (IntermediateField.adjoin K43 {XField.val r₀}).val
      (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀)) psi3mK.derivative
    rw [hg, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at e
    rw [hgx] at e
    exact e.symm
  have hu0 : (XField.val r₀ - XField.val r₁) * (XField.val r₀ - XField.val r₂)
      * (XField.val r₀ - XField.val r₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₀₁') (sub_ne_zero.mpr h₀₂'))
      (sub_ne_zero.mpr h₀₃')
  have huS0 : (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
      psi3mK.derivative
      : ↥(IntermediateField.adjoin K43 {XField.val r₀})) ≠ 0 := by
    intro hcon
    apply hu0
    have h := congrArg
      (fun z : ↥(IntermediateField.adjoin K43 {XField.val r₀}) => (z : Kbar)) hcon
    rw [huScoe] at h
    simpa using h
  have hNu : Algebra.norm K43
      (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
        psi3mK.derivative)
      = algebraMap ℚ K43 (-3455881 / 27) := by
    have hx_int : IsIntegral K43 (XField.val r₀) :=
      isIntegral_of_psi3_isRoot hxroot
    have hnormu := Algebra.norm_eq_prod_embeddings K43 Kbar
      (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
        psi3mK.derivative)
    have hstep1 : ∏ σ : ↥(IntermediateField.adjoin K43 {XField.val r₀})
          →ₐ[K43] Kbar,
          σ (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
            psi3mK.derivative)
        = ∏ y : {y // y ∈ (minpoly K43 (XField.val r₀)).aroots Kbar},
            ((psi3mK.derivative).map (algebraMap K43 Kbar)).eval y.val :=
      (Fintype.prod_equiv (IntermediateField.algHomAdjoinIntegralEquiv K43
          hx_int).symm
        (fun y : {y // y ∈ (minpoly K43 (XField.val r₀)).aroots Kbar} =>
          ((psi3mK.derivative).map (algebraMap K43 Kbar)).eval y.val)
        (fun σ : ↥(IntermediateField.adjoin K43 {XField.val r₀}) →ₐ[K43] Kbar =>
          σ (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
            psi3mK.derivative))
        (fun y => by
          rw [← Polynomial.aeval_algHom_apply,
            IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen,
            Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map])).symm
    have hstep2 : ∏ y : {y // y ∈ (minpoly K43 (XField.val r₀)).aroots Kbar},
          ((psi3mK.derivative).map (algebraMap K43 Kbar)).eval y.val
        = ∏ r ∈ E143KbarCurve.Ψ₃.roots.toFinset,
            ((psi3mK.derivative).map (algebraMap K43 Kbar)).eval r :=
      (Finset.prod_subtype E143KbarCurve.Ψ₃.roots.toFinset
        (fun r => by
          rw [Multiset.mem_toFinset, aroots_minpoly_eq_roots_of_isRoot hxroot])
        (fun r => ((psi3mK.derivative).map (algebraMap K43 Kbar)).eval r)).symm
    have hstep3 : ∏ r ∈ E143KbarCurve.Ψ₃.roots.toFinset,
          ((psi3mK.derivative).map (algebraMap K43 Kbar)).eval r
        = algebraMap ℚ Kbar (-3455881 / 27) := by
      rw [← htofin, Finset.prod_insert (by simp [h₀₁, h₀₂, h₀₃]),
        Finset.prod_insert (by simp [h₁₂, h₁₃]),
        Finset.prod_insert (by simp [h₂₃]), Finset.prod_singleton,
        hgx, hgb, hgc, hgd, ← hV2]
      ring
    rw [hstep1, hstep2, hstep3, IsScalarTower.algebraMap_apply ℚ K43 Kbar]
      at hnormu
    exact (FaithfulSMul.algebraMap_injective K43 Kbar) hnormu
  have hp2coe : ((algebraMap K43 ↥(IntermediateField.adjoin K43 {XField.val r₀})
        (algebraMap ℚ K43 (-3455881 / 27))
      / (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
          psi3mK.derivative) ^ 2
      : ↥(IntermediateField.adjoin K43 {XField.val r₀})) : Kbar)
      = ((XField.val r₁ - XField.val r₂) * (XField.val r₁ - XField.val r₃)
          * (XField.val r₂ - XField.val r₃)) ^ 2 := by
    rw [IntermediateField.coe_div, IntermediateField.coe_pow, huScoe,
      IntermediateField.coe_algebraMap_apply,
      ← IsScalarTower.algebraMap_apply ℚ K43 Kbar,
      div_eq_iff (pow_ne_zero 2 hu0), ← hV2]
    ring
  have hNp2 : Algebra.norm K43
      (algebraMap K43 ↥(IntermediateField.adjoin K43 {XField.val r₀})
        (algebraMap ℚ K43 (-3455881 / 27))
      / (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
          psi3mK.derivative) ^ 2)
      = (algebraMap ℚ K43 (-3455881 / 27)) ^ 2 := by
    have hmul : (algebraMap K43 ↥(IntermediateField.adjoin K43 {XField.val r₀})
          (algebraMap ℚ K43 (-3455881 / 27))
        / (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
            psi3mK.derivative) ^ 2)
        * (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
            psi3mK.derivative) ^ 2
        = algebraMap K43 ↥(IntermediateField.adjoin K43 {XField.val r₀})
          (algebraMap ℚ K43 (-3455881 / 27)) :=
      div_mul_cancel₀ _ (pow_ne_zero 2 huS0)
    have hkey := congrArg (Algebra.norm K43) hmul
    rw [map_mul, map_pow, hNu, Algebra.norm_algebraMap, hfinS] at hkey
    have h4 : (algebraMap ℚ K43 (-3455881 / 27)) ^ 4
        = (algebraMap ℚ K43 (-3455881 / 27)) ^ 2
          * (algebraMap ℚ K43 (-3455881 / 27)) ^ 2 := by ring
    rw [h4] at hkey
    exact mul_right_cancel₀ (pow_ne_zero 2 hΔ0) hkey
  -- Step 1 of §3: D(x*) is a square in M₁ (via the point above x*, using
  -- the assumed equality XField = E3Field for the y-coordinate).
  have hxne : XField.val r₀ ≠ 0 := by
    intro hcon
    have h : (0 : Kbar) = 2 := by
      rw [← he4, hcon]
      ring
    have h2K : (2 : Kbar) ≠ 0 := by
      have e : algebraMap ℚ Kbar (2 : ℚ) = (2 : Kbar) := map_ofNat _ _
      rw [← e]
      intro hc
      have hh : (2 : ℚ) = 0 :=
        (FaithfulSMul.algebraMap_injective ℚ Kbar) (by rw [hc, map_zero])
      norm_num at hh
    exact h2K h.symm
  obtain ⟨T, hT⟩ := point_of_psi3_isRoot (XField.val r₀) hxroot
  have hyE3 : coordY T.1 ∈ E3Field :=
    IntermediateField.subset_adjoin K43 E3Coords (coordY_mem_E3Coords T)
  have hyX : coordY T.1 ∈ XField := hEq ▸ hyE3
  have h2X : (2 : Kbar) ∈ XField := by
    have h : algebraMap K43 Kbar (2 : K43) ∈ XField :=
      IntermediateField.algebraMap_mem XField (2 : K43)
    have e : algebraMap K43 Kbar (2 : K43) = (2 : Kbar) := map_ofNat _ 2
    rwa [e] at h
  have hwX : (2 * coordY T.1 + 1 : Kbar) ∈ XField :=
    add_mem (mul_mem h2X hyX) (IntermediateField.one_mem XField)
  have hDsq : (2 * coordY T.1 + 1) ^ 2 = DpolyKbar.eval (XField.val r₀) := by
    cases hP : T.1 with
    | zero =>
      exfalso
      apply hxne
      have hz : coordX T.1 = 0 := by rw [hP]; rfl
      rw [hT] at hz
      exact hz
    | some x' y' hns' =>
      have hx' : x' = XField.val r₀ := by
        rw [hP, coordX_some] at hT
        exact hT
      have hy' : coordY (WeierstrassCurve.Affine.Point.some x' y' hns') = y' := by
        rw [coordY_some]
      have hEqn : E143KbarCurve.Equation x' y' :=
        (WeierstrassCurve.Affine.nonsingular_iff x' y').mp hns' |>.1
      have hEqn2 : y' ^ 2 + y' = x' ^ 3 - x' ^ 2 - x' - 2 :=
        (curve_equation x' y').mp hEqn
      rw [hy', DpolyKbar_eval, ← hx']
      linear_combination 4 * hEqn2
  have hDX : DpolyKbar.eval (XField.val r₀) ∈ XField := by
    rw [← hDsq]
    exact pow_mem hwX 2
  have hsqM : IsSquare (⟨DpolyKbar.eval (XField.val r₀), hdM⟩ : ↥M₁) := by
    have hdF : (⟨DpolyKbar.eval (XField.val r₀), hDX⟩ :
        ↥XField) ∈ IntermediateField.fixedField (Subgroup.zpowers σ) := by
      apply (fixedField_mem_iff_map_mem σ _).mpr
      rw [hM₁def] at hdM
      exact hdM
    have hnormF : Algebra.norm
        ↥(IntermediateField.fixedField (Subgroup.zpowers σ))
        (⟨DpolyKbar.eval (XField.val r₀), hDX⟩ : ↥XField)
        = (⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩,
            hdF⟩ :
          ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) ^ 3 := by
      have e : (⟨DpolyKbar.eval (XField.val r₀), hDX⟩ :
          ↥XField) = algebraMap
          ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) ↥XField
          ⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩,
            hdF⟩ := by
        apply Subtype.ext
        rfl
      have h2 : Algebra.norm
          ↥(IntermediateField.fixedField (Subgroup.zpowers σ))
          (algebraMap
            ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) ↥XField
            ⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdF⟩)
          = (⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdF⟩ :
            ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) ^ 3 := by
        rw [Algebra.norm_algebraMap, hfin3]
      rw [← e] at h2
      exact h2
    have hsqX : IsSquare (⟨DpolyKbar.eval (XField.val r₀), hDX⟩ :
        ↥XField) := by
      refine ⟨⟨2 * coordY T.1 + 1, hwX⟩, ?_⟩
      apply Subtype.ext
      show DpolyKbar.eval (XField.val r₀)
        = (2 * coordY T.1 + 1) * (2 * coordY T.1 + 1)
      rw [← hDsq]
      ring
    obtain ⟨w, hw⟩ := hsqX
    have hnormw : Algebra.norm
        ↥(IntermediateField.fixedField (Subgroup.zpowers σ))
        (⟨DpolyKbar.eval (XField.val r₀), hDX⟩ : ↥XField)
        = (Algebra.norm
          ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) w) ^ 2 := by
      have h2 : Algebra.norm
            ↥(IntermediateField.fixedField (Subgroup.zpowers σ))
            (⟨DpolyKbar.eval (XField.val r₀), hDX⟩ : ↥XField)
          = Algebra.norm
            ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) (w * w) :=
        congrArg (Algebra.norm
          ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) hw
      rw [map_mul] at h2
      exact h2.trans (pow_two _).symm
    have hsqF : IsSquare (⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩,
          hdF⟩ :
        ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) := by
      have hdF0 : (⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩,
            hdF⟩ :
          ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) ≠ 0 := by
        intro hcon
        apply hDv0
        have h := congrArg
          (fun z : ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) =>
            ((z : ↥XField) : Kbar)) hcon
        simpa using h
      refine ⟨Algebra.norm
          ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) w
        / ⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩,
            hdF⟩, ?_⟩
      have hnormw' : (Algebra.norm
            ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) w) ^ 2
          = (⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdF⟩ :
            ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) ^ 3 :=
        hnormw.symm.trans hnormF
      rw [← pow_two, div_pow, hnormw',
        show (⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdF⟩ :
            ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) ^ 3
          = (⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdF⟩ :
            ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) ^ 2
            * ⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdF⟩ by ring]
      exact (mul_div_cancel_left₀ _
        (pow_ne_zero 2 hdF0)).symm
    obtain ⟨z, hz⟩ := hsqF
    have hzM : ((z : ↥XField) : Kbar) ∈ M₁ := by
      rw [hM₁def]
      exact (fixedField_mem_iff_map_mem σ z.1).mp z.2
    refine ⟨⟨(z : Kbar), hzM⟩, ?_⟩
    apply Subtype.ext
    have hzc := congrArg
      (fun w : ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) =>
        ((w : ↥XField) : Kbar)) hz
    exact hzc
  have finish_of_square_dS : IsSquare
      (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
        DpolyK43) → False := by
    rintro ⟨w, hw⟩
    exact r0_not_isSquare ⟨Algebra.norm K43 w, by
      rw [← hnorm, hw, map_mul]⟩
  -- Towers: S₀ = S restricted to XField, M₀ = M₁ restricted, B₀ = S₀ in M₀.
  have hSX : IntermediateField.adjoin K43 {XField.val r₀} ≤ XField :=
    le_trans hadjS hM₁le
  have hS0M0 : (IntermediateField.adjoin K43 {XField.val r₀}).restrict hSX
      ≤ M₁.restrict hM₁le := by
    intro y hy
    exact (IntermediateField.mem_restrict _ _).mpr
      (hadjS ((IntermediateField.mem_restrict _ _).mp hy))
  have hfinS0 : Module.finrank K43
      ↥((IntermediateField.adjoin K43 {XField.val r₀}).restrict hSX) = 4 :=
    (IntermediateField.restrictAlgEquiv hSX).toLinearEquiv.finrank_eq.symm.trans
      hfinS
  have hM0eqF0 : M₁.restrict hM₁le
      = IntermediateField.fixedField (Subgroup.zpowers σ) := by
    ext y
    rw [IntermediateField.mem_restrict, hM₁def, IntermediateField.mem_map]
    constructor
    · rintro ⟨z, hz, hzy⟩
      have h : z = y := Subtype.ext hzy
      rwa [h] at hz
    · intro hy
      exact ⟨y, hy, rfl⟩
  have hfinM0X : Module.finrank ↥(M₁.restrict hM₁le) ↥XField = 3 := by
    rw [hM0eqF0]
    exact hfin3
  have e1 : Module.finrank K43 ↥XField
      = Module.finrank K43 ↥(M₁.restrict hM₁le)
        * Module.finrank ↥(M₁.restrict hM₁le) ↥XField :=
    (Module.finrank_mul_finrank K43 ↥(M₁.restrict hM₁le) ↥XField).symm
  have e2 : Module.finrank K43 ↥(M₁.restrict hM₁le)
      = Module.finrank K43
          ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
            hSX).restrict hS0M0)
        * Module.finrank
          ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
            hSX).restrict hS0M0) ↥(M₁.restrict hM₁le) :=
    (Module.finrank_mul_finrank K43
      ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict hSX).restrict
        hS0M0) ↥(M₁.restrict hM₁le)).symm
  have e3 : Module.finrank K43
      ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict hSX).restrict
        hS0M0) = 4 :=
    (IntermediateField.restrictAlgEquiv hS0M0).toLinearEquiv.finrank_eq.symm.trans
      hfinS0
  have hprod : Module.finrank K43 ↥XField
      = 12 * Module.finrank
          ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
            hSX).restrict hS0M0) ↥(M₁.restrict hM₁le) := by
    rw [e1, e2, e3, hfinM0X]
    ring
  have hfSM : Module.finrank
        ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
          hSX).restrict hS0M0) ↥(M₁.restrict hM₁le) = 1
      ∨ Module.finrank
        ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
          hSX).restrict hS0M0) ↥(M₁.restrict hM₁le) = 2 := by
    have hpos : 0 < Module.finrank
        ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
          hSX).restrict hS0M0) ↥(M₁.restrict hM₁le) := Module.finrank_pos
    have hle : Module.finrank K43 ↥XField ≤ 24 := finrank_XField_le
    omega
  rcases hfSM with hfSM1 | hfSM2
  · -- Case [M₀ : B₀] = 1: then S₀ = M₀, so S = M₁ and Step 1 closes.
    have hS0M0eq : (IntermediateField.adjoin K43 {XField.val r₀}).restrict hSX
        = M₁.restrict hM₁le := by
      apply IntermediateField.eq_of_le_of_finrank_eq hS0M0
      rw [e2, e3, hfSM1, mul_one]
      exact hfinS0
    have hSeqM1 : IntermediateField.adjoin K43 {XField.val r₀} = M₁ := by
      have eS : ((IntermediateField.adjoin K43 {XField.val r₀}).restrict
            hSX).map XField.val
          = IntermediateField.adjoin K43 {XField.val r₀} :=
        restrict_map_val_eq hSX
      have eM : (M₁.restrict hM₁le).map XField.val = M₁ :=
        restrict_map_val_eq hM₁le
      rw [← eS, ← eM, hS0M0eq]
    obtain ⟨w, hw⟩ := hsqM
    refine finish_of_square_dS ⟨⟨(w : Kbar), hSeqM1.symm ▸ w.2⟩, ?_⟩
    apply Subtype.ext
    rw [hdScoe]
    have hwc := congrArg (fun z : ↥M₁ => (z : Kbar)) hw
    exact hwc
  · -- Case [M₀ : B₀] = 2: the quadratic analysis over B₀.
    have e4 : Module.finrank K43 ↥XField
        = Module.finrank K43
            ↥((IntermediateField.adjoin K43 {XField.val r₀}).restrict hSX)
          * Module.finrank
            ↥((IntermediateField.adjoin K43 {XField.val r₀}).restrict hSX)
            ↥XField :=
      (Module.finrank_mul_finrank K43
        ↥((IntermediateField.adjoin K43 {XField.val r₀}).restrict hSX)
        ↥XField).symm
    have hfin6 : Module.finrank
        ↥((IntermediateField.adjoin K43 {XField.val r₀}).restrict hSX)
        ↥XField = 6 := by
      rw [hfinS0] at e4
      omega
    have hr₀S : r₀ ∈ (IntermediateField.adjoin K43 {XField.val r₀}).restrict
        hSX := by
      rw [IntermediateField.mem_restrict]
      exact IntermediateField.subset_adjoin K43 _ (Set.mem_singleton _)
    obtain ⟨τ, hτ12, hτ21, hτ33⟩ := inputB'_transposition
      ((IntermediateField.adjoin K43 {XField.val r₀}).restrict hSX)
      hr₀aeval hr₁aeval hr₂aeval hr₃aeval h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃ hfin hr₀S
      hfin6
    have hP10 : (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₁₂) (sub_ne_zero.mpr h₁₃))
        (sub_ne_zero.mpr h₂₃)
    have hP1notS0 : ¬ ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃))
        ∈ (IntermediateField.adjoin K43 {XField.val r₀}).restrict hSX := by
      intro hmem
      have hτP : τ ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃))
          = (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃) := by
        have h := AlgEquiv.commutes τ
          (⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hmem⟩ :
            ↥((IntermediateField.adjoin K43 {XField.val r₀}).restrict hSX))
        rwa [IntermediateField.algebraMap_apply] at h
      have hτP2 : τ ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃))
          = -((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) := by
        simp only [map_mul, map_sub, hτ12, hτ21, hτ33]
        ring
      rw [hτP] at hτP2
      apply hP10
      linear_combination hτP2 / 2
    have hrootmem : ∀ z ∈ ({r₀, r₁, r₂, r₃} : Finset ↥XField),
        aeval z psi3mK = 0 := by
      intro z hz
      have hz2 : z ∈ (psi3mK.aroots ↥XField).toFinset := hfin ▸ hz
      rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hz2
      exact hz2.2
    have hσmem : ∀ z ∈ ({r₁, r₂, r₃} : Finset ↥XField),
        σ z ∈ ({r₁, r₂, r₃} : Finset ↥XField) := by
      intro z hz
      have hzroot : aeval z psi3mK = 0 := by
        apply hrootmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      have hroot : aeval (σ z) psi3mK = 0 := by
        have h : aeval ((AlgEquiv.toAlgHom σ) z) psi3mK = 0 := by
          rw [Polynomial.aeval_algHom_apply, hzroot, map_zero]
        exact h
      have hmem4 : σ z ∈ ({r₀, r₁, r₂, r₃} : Finset ↥XField) := by
        rw [← hfin, Multiset.mem_toFinset, Polynomial.mem_aroots]
        exact ⟨psi3mK_monic.ne_zero, hroot⟩
      have hne : σ z ≠ r₀ := by
        intro hcon
        have h2 : σ.symm (σ z) = σ.symm r₀ := congrArg σ.symm hcon
        have hσfix' : σ.symm r₀ = r₀ := by
          have h3 : σ.symm (σ r₀) = r₀ := AlgEquiv.symm_apply_apply σ r₀
          rwa [hr₀fix] at h3
        rw [AlgEquiv.symm_apply_apply, hσfix'] at h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h <;> rw [h] at h2
        · exact h₀₁ h2.symm
        · exact h₀₂ h2.symm
        · exact h₀₃ h2.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem4 ⊢
      rcases hmem4 with h | h | h | h
      · exact absurd h hne
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hsign : σ ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃))
          = (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)
        ∨ σ ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃))
          = -((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) := by
      have hσP : σ ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃))
          = (σ r₁ - σ r₂) * (σ r₁ - σ r₃) * (σ r₂ - σ r₃) := by
        simp only [map_mul, map_sub]
      have h1 := hσmem r₁ (by simp)
      have h2 := hσmem r₂ (by simp)
      have h3 := hσmem r₃ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
      have hinj : ∀ a b : ↥XField, σ a = σ b → a = b := by
        intro a b h
        rw [← AlgEquiv.symm_apply_apply σ a, h, AlgEquiv.symm_apply_apply σ b]
      have d12 : σ r₁ ≠ σ r₂ := fun h => h₁₂ (hinj _ _ h)
      have d13 : σ r₁ ≠ σ r₃ := fun h => h₁₃ (hinj _ _ h)
      have d23 : σ r₂ ≠ σ r₃ := fun h => h₂₃ (hinj _ _ h)
      rw [hσP]
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        rcases h3 with h3 | h3 | h3
      · exact (d12 (by rw [h1, h2])).elim
      · exact (d12 (by rw [h1, h2])).elim
      · exact (d12 (by rw [h1, h2])).elim
      · exact (d13 (by rw [h1, h3])).elim
      · exact (d23 (by rw [h2, h3])).elim
      · (rw [h1, h2, h3]; left; ring)
      · exact (d13 (by rw [h1, h3])).elim
      · (rw [h1, h2, h3]; right; ring)
      · exact (d23 (by rw [h2, h3])).elim
      · exact (d23 (by rw [h2, h3])).elim
      · exact (d13 (by rw [h1, h3])).elim
      · (rw [h1, h2, h3]; right; ring)
      · exact (d12 (by rw [h1, h2])).elim
      · exact (d12 (by rw [h1, h2])).elim
      · exact (d12 (by rw [h1, h2])).elim
      · (rw [h1, h2, h3]; left; ring)
      · exact (d13 (by rw [h1, h3])).elim
      · exact (d23 (by rw [h2, h3])).elim
      · exact (d23 (by rw [h2, h3])).elim
      · (rw [h1, h2, h3]; left; ring)
      · exact (d13 (by rw [h1, h3])).elim
      · (rw [h1, h2, h3]; right; ring)
      · exact (d23 (by rw [h2, h3])).elim
      · exact (d13 (by rw [h1, h3])).elim
      · exact (d12 (by rw [h1, h2])).elim
      · exact (d12 (by rw [h1, h2])).elim
      · exact (d12 (by rw [h1, h2])).elim
    have hσP1 : σ ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃))
        = (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃) := by
      rcases hsign with h | h
      · exact h
      · exfalso
        apply hP10
        have h3 : σ (σ (σ ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃))))
            = (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃) := by
          have hpow : σ ^ 3 = 1 := by
            have hh := pow_orderOf_eq_one σ
            rwa [hσ3] at hh
          have hh := DFunLike.congr_fun hpow
            ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃))
          simpa [pow_succ, AlgEquiv.mul_apply, AlgEquiv.one_apply] using hh
        have e1 : σ (σ ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)))
            = (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃) := by
          rw [h, map_neg, h, neg_neg]
        have e2 : σ (σ (σ ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃))))
            = -((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) := by
          rw [e1]
          exact h
        rw [e2] at h3
        linear_combination -h3 / 2
    have hvalP1X : XField.val ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃))
        = (XField.val r₁ - XField.val r₂) * (XField.val r₁ - XField.val r₃)
          * (XField.val r₂ - XField.val r₃) := by
      simp only [map_mul, map_sub]
    have hP1F : (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)
        ∈ IntermediateField.fixedField (Subgroup.zpowers σ) :=
      mem_fixedField_zpowers_of_apply_eq σ hσP1
    have hP1M : XField.val ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ∈ M₁ := by
      rw [hM₁def]
      exact (IntermediateField.mem_map
        (IntermediateField.fixedField (Subgroup.zpowers σ))).mpr
        ⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1F, rfl⟩
    have hP1M0 : (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃) ∈ M₁.restrict hM₁le :=
      (IntermediateField.mem_restrict _ _).mpr hP1M
    have hP1sqS0 : ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2
        ∈ (IntermediateField.adjoin K43 {XField.val r₀}).restrict hSX := by
      apply (IntermediateField.mem_restrict _ _).mpr
      show XField.val (((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2)
        ∈ IntermediateField.adjoin K43 {XField.val r₀}
      rw [map_pow, hvalP1X, ← hp2coe]
      exact (algebraMap K43 ↥(IntermediateField.adjoin K43 {XField.val r₀})
        (algebraMap ℚ K43 (-3455881 / 27))
        / (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
            psi3mK.derivative) ^ 2).2
    -- the quadratic analysis over B₀ = S₀ viewed inside M₀
    obtain ⟨u₁, hu₁⟩ := hsqM
    have huM0 : (⟨(u₁ : Kbar), hM₁le u₁.2⟩ : ↥XField) ∈ M₁.restrict hM₁le :=
      (IntermediateField.mem_restrict _ _).mpr u₁.2
    have hdM₀ : (⟨DpolyKbar.eval (XField.val r₀), hDX⟩ : ↥XField)
        ∈ M₁.restrict hM₁le :=
      (IntermediateField.mem_restrict _ _).mpr hdM
    have hdS0 : (⟨DpolyKbar.eval (XField.val r₀), hDX⟩ : ↥XField)
        ∈ (IntermediateField.adjoin K43 {XField.val r₀}).restrict hSX :=
      (IntermediateField.mem_restrict _ _).mpr hdS
    have huM : (⟨⟨(u₁ : Kbar), hM₁le u₁.2⟩, huM0⟩ : ↥(M₁.restrict hM₁le)) ^ 2
        = ⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdM₀⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      have hwc := congrArg (fun z : ↥M₁ => (z : Kbar)) hu₁
      rw [pow_two (⟨⟨(u₁ : Kbar), hM₁le u₁.2⟩, huM0⟩ :
        ↥(M₁.restrict hM₁le))]
      exact hwc.symm
    have hgen : (⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩ :
          ↥(M₁.restrict hM₁le)) ^ 2
        = algebraMap
          ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
            hSX).restrict hS0M0) ↥(M₁.restrict hM₁le)
          ⟨(⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩ :
              ↥(M₁.restrict hM₁le)) ^ 2,
            (IntermediateField.mem_restrict _ _).mpr hP1sqS0⟩ := by
      apply Subtype.ext
      rw [IntermediateField.algebraMap_apply]
    have hdM₀eq : (⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdM₀⟩ :
          ↥(M₁.restrict hM₁le))
        = algebraMap
          ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
            hSX).restrict hS0M0) ↥(M₁.restrict hM₁le)
          ⟨⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdM₀⟩,
            (IntermediateField.mem_restrict _ _).mpr hdS0⟩ := by
      apply Subtype.ext
      rw [IntermediateField.algebraMap_apply]
    have hP1notrange : (⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩ :
          ↥(M₁.restrict hM₁le))
        ∉ Set.range (algebraMap
          ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
            hSX).restrict hS0M0) ↥(M₁.restrict hM₁le)) := by
      rintro ⟨eB, heB⟩
      apply hP1notS0
      have h1 : ((eB : ↥(M₁.restrict hM₁le)) : ↥XField)
          = (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃) := by
        have h := congrArg (fun z : ↥(M₁.restrict hM₁le) => (z : ↥XField)) heB
        rwa [IntermediateField.algebraMap_apply] at h
      rw [← h1]
      exact (IntermediateField.mem_restrict _ _).mp eB.2
    have hli : LinearIndependent
        ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
          hSX).restrict hS0M0)
        (![1, ⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩] : Fin 2 → ↥(M₁.restrict hM₁le)) := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have hb0 : b = 0 := by
        by_contra hb
        apply hP1notrange
        have hb' : algebraMap
            ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
              hSX).restrict hS0M0) ↥(M₁.restrict hM₁le) b ≠ 0 := by
          intro hcon
          apply hb
          exact (FaithfulSMul.algebraMap_injective
            ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
              hSX).restrict hS0M0) ↥(M₁.restrict hM₁le))
            (by rw [hcon, map_zero])
        have h1 : algebraMap
            ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
              hSX).restrict hS0M0) ↥(M₁.restrict hM₁le) b
            * ⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩
            = algebraMap
              ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
                hSX).restrict hS0M0) ↥(M₁.restrict hM₁le) (-a) := by
          have h := hab
          rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
          rw [map_neg]
          linear_combination h
        refine ⟨-a / b, ?_⟩
        rw [map_div₀, ← h1]
        exact mul_div_cancel_left₀ _ hb'
      have ha0 : a = 0 := by
        rw [hb0, zero_smul, add_zero] at hab
        rw [← Algebra.algebraMap_eq_smul_one] at hab
        exact (FaithfulSMul.algebraMap_injective
          ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
            hSX).restrict hS0M0) ↥(M₁.restrict hM₁le))
          (by rw [hab, map_zero])
      exact ⟨ha0, hb0⟩
    have hfinspan : Module.finrank
        ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
          hSX).restrict hS0M0)
        ↥(Submodule.span
          ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
            hSX).restrict hS0M0)
          (Set.range (![1, ⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩] : Fin 2 → ↥(M₁.restrict hM₁le)))) = 2 :=
      finrank_span_eq_card hli
    have htop : Submodule.span
        ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
          hSX).restrict hS0M0)
        (Set.range (![1, ⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩] : Fin 2 → ↥(M₁.restrict hM₁le))) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hfinspan]
      exact hfSM2.symm
    have huMmem : (⟨⟨(u₁ : Kbar), hM₁le u₁.2⟩, huM0⟩ : ↥(M₁.restrict hM₁le))
        ∈ Submodule.span
          ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
            hSX).restrict hS0M0)
          (Set.range (![1, ⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩] : Fin 2 → ↥(M₁.restrict hM₁le))) := by
      rw [htop]
      exact Submodule.mem_top
    have hrange : Set.range (![1, ⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩] : Fin 2 → ↥(M₁.restrict hM₁le))
        = {1, ⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · intro hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
    rw [hrange] at huMmem
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp huMmem
    have hsq : (⟨⟨(u₁ : Kbar), hM₁le u₁.2⟩, huM0⟩ : ↥(M₁.restrict hM₁le)) ^ 2
        = (algebraMap
            ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
              hSX).restrict hS0M0) ↥(M₁.restrict hM₁le) a) ^ 2
          + (algebraMap
              ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
                hSX).restrict hS0M0) ↥(M₁.restrict hM₁le) b) ^ 2
            * algebraMap
              ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
                hSX).restrict hS0M0) ↥(M₁.restrict hM₁le)
              ⟨(⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩ :
                  ↥(M₁.restrict hM₁le)) ^ 2,
                (IntermediateField.mem_restrict _ _).mpr hP1sqS0⟩
          + 2 * algebraMap
              ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
                hSX).restrict hS0M0) ↥(M₁.restrict hM₁le) a
            * algebraMap
              ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
                hSX).restrict hS0M0) ↥(M₁.restrict hM₁le) b
            * ⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩ := by
      have e1 : (⟨⟨(u₁ : Kbar), hM₁le u₁.2⟩, huM0⟩ : ↥(M₁.restrict hM₁le))
          = algebraMap
              ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
                hSX).restrict hS0M0) ↥(M₁.restrict hM₁le) a
            + algebraMap
              ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
                hSX).restrict hS0M0) ↥(M₁.restrict hM₁le) b
              * ⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩ := by
        rw [← hab, Algebra.smul_def, Algebra.smul_def, mul_one]
      rw [e1, ← hgen]
      ring
    have hzero : (a ^ 2 + b ^ 2
          * ⟨(⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩ :
              ↥(M₁.restrict hM₁le)) ^ 2,
              (IntermediateField.mem_restrict _ _).mpr hP1sqS0⟩
          - ⟨⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdM₀⟩,
              (IntermediateField.mem_restrict _ _).mpr hdS0⟩)
        • (1 : ↥(M₁.restrict hM₁le)) + (2 * a * b)
          • ⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩ = 0 := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_one, map_sub, map_add,
        map_mul, map_pow, map_pow, map_mul, map_mul,
        show algebraMap
            ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
              hSX).restrict hS0M0) ↥(M₁.restrict hM₁le)
            (2 : ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
              hSX).restrict hS0M0))
          = (2 : ↥(M₁.restrict hM₁le)) from map_ofNat _ _,
        ← hdM₀eq]
      linear_combination huM - hsq
    have hcoef : 2 * a * b = 0 :=
      (LinearIndependent.pair_iff.mp hli _ _ hzero).2
    have hφd : (IntermediateField.restrictAlgEquiv hS0M0)
          ⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdS0⟩
        = ⟨⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdM₀⟩,
            (IntermediateField.mem_restrict _ _).mpr hdS0⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      rfl
    have hψd : (IntermediateField.restrictAlgEquiv hSX)
          (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
            DpolyK43)
        = ⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdS0⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      exact hdScoe
    have h2B : (2 : ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
        hSX).restrict hS0M0)) ≠ 0 := by
      have e1 : algebraMap ℚ K43 (2 : ℚ) = (2 : K43) := map_ofNat _ _
      have e2 : algebraMap K43
          ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
            hSX).restrict hS0M0) (2 : K43)
          = (2 : ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
            hSX).restrict hS0M0)) := map_ofNat _ _
      rw [← e2]
      intro hcon
      have h : (2 : K43) = 0 :=
        (FaithfulSMul.algebraMap_injective K43 _) (by rw [hcon, map_zero])
      rw [← e1] at h
      have h' : (2 : ℚ) = 0 :=
        (FaithfulSMul.algebraMap_injective ℚ K43) (by rw [h, map_zero])
      norm_num at h'
    rcases mul_eq_zero.mp hcoef with h2a | hb0
    · -- 2 * a = 0, hence a = 0: then dB = b² · cB and the norm finish applies.
      have ha0 : a = 0 := by
        rcases mul_eq_zero.mp h2a with h2 | ha
        · exact absurd h2 h2B
        · exact ha
      have huMeq2 : (⟨⟨(u₁ : Kbar), hM₁le u₁.2⟩, huM0⟩ : ↥(M₁.restrict hM₁le))
          = algebraMap
              ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
                hSX).restrict hS0M0) ↥(M₁.restrict hM₁le) b
            * ⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩ := by
        rw [← hab, ha0, zero_smul, zero_add, Algebra.smul_def]
      have hdB2 : (⟨⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdM₀⟩,
            (IntermediateField.mem_restrict _ _).mpr hdS0⟩ :
          ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
            hSX).restrict hS0M0))
          = b ^ 2 * ⟨(⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩ :
              ↥(M₁.restrict hM₁le)) ^ 2,
              (IntermediateField.mem_restrict _ _).mpr hP1sqS0⟩ := by
        apply (FaithfulSMul.algebraMap_injective
          ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
            hSX).restrict hS0M0) ↥(M₁.restrict hM₁le))
        rw [map_mul, map_pow, ← hgen, ← hdM₀eq, ← huM, huMeq2]
        ring
      have hφc : (IntermediateField.restrictAlgEquiv hS0M0)
            ⟨((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2, hP1sqS0⟩
          = ⟨(⟨(r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃), hP1M0⟩ :
              ↥(M₁.restrict hM₁le)) ^ 2,
              (IntermediateField.mem_restrict _ _).mpr hP1sqS0⟩ := by
        apply Subtype.ext
        apply Subtype.ext
        rfl
      have hdS0eq : ⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdS0⟩
          = ((IntermediateField.restrictAlgEquiv hS0M0).symm b) ^ 2
            * ⟨((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2, hP1sqS0⟩ := by
        have h1 : (IntermediateField.restrictAlgEquiv hS0M0)
            (((IntermediateField.restrictAlgEquiv hS0M0).symm b) ^ 2
              * ⟨((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2, hP1sqS0⟩)
            = (⟨⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdM₀⟩,
                (IntermediateField.mem_restrict _ _).mpr hdS0⟩ :
              ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
                hSX).restrict hS0M0)) := by
          rw [map_mul, map_pow, AlgEquiv.apply_symm_apply, hφc, hdB2]
        have hφd' : (IntermediateField.restrictAlgEquiv hS0M0).symm
              (⟨⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdM₀⟩,
                (IntermediateField.mem_restrict _ _).mpr hdS0⟩ :
              ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
                hSX).restrict hS0M0))
            = ⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdS0⟩ :=
          (AlgEquiv.symm_apply_eq (IntermediateField.restrictAlgEquiv hS0M0)).mpr hφd.symm
        have h2 := congrArg (IntermediateField.restrictAlgEquiv hS0M0).symm h1
        rw [AlgEquiv.symm_apply_apply, hφd'] at h2
        exact h2.symm
      have hψp : (IntermediateField.restrictAlgEquiv hSX)
            (algebraMap K43 ↥(IntermediateField.adjoin K43 {XField.val r₀})
              (algebraMap ℚ K43 (-3455881 / 27))
            / (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
                psi3mK.derivative) ^ 2)
          = ⟨((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2, hP1sqS0⟩ := by
        apply Subtype.ext
        apply Subtype.ext
        show ((algebraMap K43 ↥(IntermediateField.adjoin K43 {XField.val r₀})
              (algebraMap ℚ K43 (-3455881 / 27))
            / (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
                psi3mK.derivative) ^ 2 :
            ↥(IntermediateField.adjoin K43 {XField.val r₀})) : Kbar)
          = (XField.val ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃))) ^ 2
        rw [hp2coe, hvalP1X]
      have hψc : (IntermediateField.restrictAlgEquiv hSX).symm
            ⟨((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2, hP1sqS0⟩
          = algebraMap K43 ↥(IntermediateField.adjoin K43 {XField.val r₀})
              (algebraMap ℚ K43 (-3455881 / 27))
            / (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
                psi3mK.derivative) ^ 2 :=
        (AlgEquiv.symm_apply_eq (IntermediateField.restrictAlgEquiv hSX)).mpr hψp.symm
      apply r0_not_isSquare
      have hdSeq : aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
            DpolyK43
          = ((IntermediateField.restrictAlgEquiv hSX).symm
              ((IntermediateField.restrictAlgEquiv hS0M0).symm b)) ^ 2
            * (algebraMap K43 ↥(IntermediateField.adjoin K43 {XField.val r₀})
                (algebraMap ℚ K43 (-3455881 / 27))
              / (aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
                  psi3mK.derivative) ^ 2) := by
        have h1 : (IntermediateField.restrictAlgEquiv hSX).symm
              ⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdS0⟩
            = aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
              DpolyK43 :=
          (AlgEquiv.symm_apply_eq (IntermediateField.restrictAlgEquiv hSX)).mpr hψd.symm
        rw [← h1, hdS0eq, map_mul, map_pow, hψc]
      refine ⟨Algebra.norm K43
          ((IntermediateField.restrictAlgEquiv hSX).symm
            ((IntermediateField.restrictAlgEquiv hS0M0).symm b))
        * algebraMap ℚ K43 (-3455881 / 27), ?_⟩
      have hΔ : algebraMap ℚ K43 (-3455881 / 27)
          = (Algebra.norm K43
              ((IntermediateField.restrictAlgEquiv hSX).symm
                ((IntermediateField.restrictAlgEquiv hS0M0).symm b))) ^ 2
            * (algebraMap ℚ K43 (-3455881 / 27)) ^ 2 :=
        hnorm.symm.trans (by
          rw [hdSeq, map_mul, map_pow, hNp2])
      conv_lhs => rw [hΔ]
      ring
    · -- b = 0: then dB = a², transported back to the stem field.
      have huMeq : (⟨⟨(u₁ : Kbar), hM₁le u₁.2⟩, huM0⟩ : ↥(M₁.restrict hM₁le))
          = algebraMap
              ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
                hSX).restrict hS0M0) ↥(M₁.restrict hM₁le) a := by
        rw [← hab, hb0, zero_smul, add_zero, Algebra.smul_def, mul_one]
      have hdB : (⟨⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdM₀⟩,
            (IntermediateField.mem_restrict _ _).mpr hdS0⟩ :
          ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
            hSX).restrict hS0M0)) = a ^ 2 := by
        apply (FaithfulSMul.algebraMap_injective
          ↥(((IntermediateField.adjoin K43 {XField.val r₀}).restrict
            hSX).restrict hS0M0) ↥(M₁.restrict hM₁le))
        rw [map_pow, ← hdM₀eq, ← huM, huMeq]
      have e2 : (IntermediateField.restrictAlgEquiv hS0M0).symm (a ^ 2)
          = ⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdS0⟩ := by
        rw [← hdB]
        exact (AlgEquiv.symm_apply_eq (IntermediateField.restrictAlgEquiv hS0M0)).mpr hφd.symm
      have e3 : (IntermediateField.restrictAlgEquiv hSX).symm
            ⟨⟨DpolyKbar.eval (XField.val r₀), hDX⟩, hdS0⟩
          = aeval (IntermediateField.AdjoinSimple.gen K43 (XField.val r₀))
            DpolyK43 :=
        (AlgEquiv.symm_apply_eq (IntermediateField.restrictAlgEquiv hSX)).mpr hψd.symm
      refine finish_of_square_dS
        ⟨(IntermediateField.restrictAlgEquiv hSX).symm
          ((IntermediateField.restrictAlgEquiv hS0M0).symm a), ?_⟩
      have e1 : (IntermediateField.restrictAlgEquiv hSX).symm
            ((IntermediateField.restrictAlgEquiv hS0M0).symm (a ^ 2))
          = ((IntermediateField.restrictAlgEquiv hSX).symm
            ((IntermediateField.restrictAlgEquiv hS0M0).symm a)) ^ 2 := by
        rw [← map_pow, ← map_pow]
      rw [← pow_two, ← e1, e2]
      exact e3.symm

/-- The S3-8 capstone, modulo the Chebotarev input (W-S3-8-1) alone:
the five-input descent discharges the `XField ≠ E3Field` hypothesis of
the landed consumer. -/
theorem locTrivPlacesQuotientMap_injective_of_chebotarev :
    (hC : ChebotarevFrobeniusExistence) →
    Function.Injective locTrivPlacesQuotientMap :=
  fun hC => locTrivPlacesQuotientMap_injective_of_chebotarev_XField_ne hC
    xfield_ne_e3field


end Towers.BSD
