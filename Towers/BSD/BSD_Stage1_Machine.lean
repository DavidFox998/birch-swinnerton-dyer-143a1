import Mathlib
import Towers.BSD.BSD_Stage0_Grounded

/-!
# BSD_Stage1_Machine — the root-exclusion machine for Stage 1 certificates

Stage 1 of the GZ + Kolyvagin formalization plan (signed 2026-12-03).
This module proves one general fact, used by every Stage 1 certificate:

if `q : ℤ[X]` has no root in `K43 = ℚ(√−43)` detectable at a prime `p` —
precisely: the monic transform `Mpoly q` has no irreducible factor of
degree `1` or `2` over `ZMod p` — then `q` has no root in `K43` at all.

The reason: a root `α` of `q` in `K43` would make `β = L·α`
(`L = q.leadingCoeff`) an algebraic integer whose `ℤ`-minimal polynomial
has degree `≤ finrank ℚ K43 = 2`; reducing that minimal polynomial mod `p`
exhibits an irreducible factor of `Mpoly q` of degree `1` or `2` over
`ZMod p`.

The hypothesis "no small irreducible factor" is supplied in practice by a
Bézout identity `A · (Mpoly q)̄ + B · (X^(p²) − X) = 1` over `(ZMod p)[X]`
(`no_root_in_K43_of_bezout`), since an irreducible polynomial of degree
`1` or `2` over `ZMod p` always divides `X^(p²) − X`.
-/

open Polynomial

namespace Towers.BSD

/-- The monic transform of `q : ℤ[X]`: if `n = q.natDegree` and
`L = q.leadingCoeff`, then `Mpoly q = X^n + ∑_{i<n} (cᵢ · L^(n-1-i)) X^i`.
It is monic of the same degree as `q`, and `Mpoly q (L·α) = L^(n-1) · q(α)`
(see `Mpoly_aeval`), so `L·α` is integral over `ℤ` whenever `α` is a root
of `q`. -/
noncomputable def Mpoly (q : ℤ[X]) : ℤ[X] :=
  X ^ q.natDegree + ∑ i ∈ Finset.range q.natDegree,
    C (q.coeff i * q.leadingCoeff ^ (q.natDegree - 1 - i)) * X ^ i

theorem Mpoly_coeff (q : ℤ[X]) (k : ℕ) :
    (Mpoly q).coeff k = (if k = q.natDegree then 1 else 0) +
      (if k < q.natDegree then
        q.coeff k * q.leadingCoeff ^ (q.natDegree - 1 - k) else 0) := by
  unfold Mpoly
  rw [coeff_add, coeff_X_pow, AddMonoidAlgebra.coeff_sum]
  congr 1
  simp only [Finset.sum_apply', coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_range]

theorem Mpoly_monic (q : ℤ[X]) : (Mpoly q).Monic := by
  have hdeg : (Mpoly q).natDegree = q.natDegree := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [Mpoly_coeff]
      simp [Nat.not_lt.mpr hk.le, ne_of_gt hk]
    · rw [Mpoly_coeff]
      simp
  show (Mpoly q).leadingCoeff = 1
  rw [← coeff_natDegree, hdeg, Mpoly_coeff]
  simp

theorem algebraMap_int_K43 (m : ℤ) : algebraMap ℤ K43 m = (m : K43) := by
  simp

/-- The key evaluation identity for the monic transform. -/
theorem Mpoly_aeval (q : ℤ[X]) (hqn : 1 ≤ q.natDegree) (α : K43) :
    aeval ((q.leadingCoeff : K43) * α) (Mpoly q)
      = (q.leadingCoeff : K43) ^ (q.natDegree - 1) * aeval α q := by
  have hsum : aeval α q
      = ∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i : K43) * α ^ i := by
    rw [aeval_def, eval₂_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [algebraMap_int_K43]
  have hterm : ∀ i ∈ Finset.range q.natDegree,
      aeval ((q.leadingCoeff : K43) * α)
          (C (q.coeff i * q.leadingCoeff ^ (q.natDegree - 1 - i)) * X ^ i)
        = (q.leadingCoeff : K43) ^ (q.natDegree - 1) * ((q.coeff i : K43) * α ^ i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hexp : (q.natDegree - 1 - i) + i = q.natDegree - 1 := by omega
    simp only [map_mul, aeval_C, aeval_X, map_pow, algebraMap_int_K43,
      Int.cast_mul, Int.cast_pow, mul_pow]
    have hpow : (q.leadingCoeff : K43) ^ (q.natDegree - 1 - i)
        * (q.leadingCoeff : K43) ^ i
        = (q.leadingCoeff : K43) ^ (q.natDegree - 1) := by
      rw [← pow_add, hexp]
    linear_combination (q.coeff i : K43) * α ^ i * hpow
  have hpowα : α ^ q.natDegree = α ^ (q.natDegree - 1) * α := by
    rw [← pow_succ, Nat.sub_add_cancel hqn]
  have hpowL : (q.leadingCoeff : K43) ^ q.natDegree
      = (q.leadingCoeff : K43) ^ (q.natDegree - 1) * (q.leadingCoeff : K43) := by
    rw [← pow_succ, Nat.sub_add_cancel hqn]
  have hβn : ((q.leadingCoeff : K43) * α) ^ q.natDegree
      = (q.leadingCoeff : K43) ^ (q.natDegree - 1)
        * ((q.leadingCoeff : K43) * α ^ q.natDegree) := by
    rw [mul_pow, hpowL, hpowα]
    ring
  calc aeval ((q.leadingCoeff : K43) * α) (Mpoly q)
      = ((q.leadingCoeff : K43) * α) ^ q.natDegree
        + ∑ i ∈ Finset.range q.natDegree,
          aeval ((q.leadingCoeff : K43) * α)
            (C (q.coeff i * q.leadingCoeff ^ (q.natDegree - 1 - i)) * X ^ i) := by
        simp only [Mpoly, map_add, map_sum, map_pow, aeval_X]
    _ = (q.leadingCoeff : K43) ^ (q.natDegree - 1)
          * ((q.leadingCoeff : K43) * α ^ q.natDegree)
        + ∑ i ∈ Finset.range q.natDegree,
          (q.leadingCoeff : K43) ^ (q.natDegree - 1) * ((q.coeff i : K43) * α ^ i) := by
        rw [hβn]
        congr 1
        exact Finset.sum_congr rfl hterm
    _ = (q.leadingCoeff : K43) ^ (q.natDegree - 1)
          * ((q.leadingCoeff : K43) * α ^ q.natDegree
            + ∑ i ∈ Finset.range q.natDegree, (q.coeff i : K43) * α ^ i) := by
        rw [mul_add, Finset.mul_sum]
    _ = (q.leadingCoeff : K43) ^ (q.natDegree - 1) * aeval α q := by
        rw [hsum, Finset.sum_range_succ, coeff_natDegree]
        ring

/-- An irreducible polynomial of degree `1` over `ZMod p` divides
`X^(p²) − X`. -/
theorem dvd_X_pow_sub_X_of_natDegree_eq_one {p : ℕ} (hp : p.Prime)
    (r : (ZMod p)[X]) (hr : Irreducible r) (hdeg : r.natDegree = 1) :
    r ∣ X ^ (p ^ 2) - X := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hr0 : r ≠ 0 := hr.ne_zero
  have hc1 : r.coeff 1 ≠ 0 := by
    rw [← hdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hr0
  set a : ZMod p := -r.coeff 0 / r.coeff 1 with ha
  have hca : r.coeff 1 * a = -r.coeff 0 := by
    rw [ha]
    field_simp [hc1]
  have _hroot : IsRoot r a := by
    have hsum := as_sum_range_C_mul_X_pow r
    rw [hdeg] at hsum
    show eval a r = 0
    rw [hsum]
    simp only [Finset.sum_range_succ, eval_add, eval_mul, eval_C, eval_X,
      eval_pow, pow_one, mul_one, Finset.sum_range_zero, zero_add]
    rw [hca]
    simp
  have hfactor : C (r.coeff 1) * (X - C a) = r := by
    have hsum := as_sum_range_C_mul_X_pow r
    rw [hdeg] at hsum
    conv_rhs => rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one]
    rw [mul_sub, ← C_mul, hca, map_neg]
    ring
  have hdvd2 : r ∣ (X - C a) := by
    obtain ⟨u, hu⟩ := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc1)
    refine ⟨↑u⁻¹, ?_⟩
    rw [← hfactor, ← hu, mul_assoc, mul_left_comm, Units.mul_inv, mul_one]
  have hdvd3 : (X - C a) ∣ X ^ (p ^ 2) - X := by
    rw [dvd_iff_isRoot]
    show eval a (X ^ (p ^ 2) - X) = 0
    rw [eval_sub, eval_pow, eval_X]
    have hpp : a ^ (p ^ 2) = a := by
      rw [pow_two, pow_mul, ZMod.pow_card, ZMod.pow_card]
    rw [hpp, sub_self]
  exact dvd_trans hdvd2 hdvd3

/-- An irreducible polynomial of degree `2` over `ZMod p` divides
`X^(p²) − X`: its root in `AdjoinRoot r ≅ 𝔽_{p²}` satisfies the
Frobenius identity `x^(p²) = x`, so `X^(p²) − X` and `r` share the
minimal polynomial of that root. -/
theorem dvd_X_pow_sub_X_of_natDegree_eq_two {p : ℕ} (hp : p.Prime)
    (r : (ZMod p)[X]) (hr : Irreducible r) (hdeg : r.natDegree = 2) :
    r ∣ X ^ (p ^ 2) - X := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (Irreducible r) := ⟨hr⟩
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  have hr0 : r ≠ 0 := hr.ne_zero
  haveI : Module.Finite (ZMod p) (AdjoinRoot r) := (AdjoinRoot.powerBasis hr0).finite
  haveI : Fintype (AdjoinRoot r) :=
    Fintype.ofEquiv _ (AdjoinRoot.powerBasis hr0).basis.equivFun.symm.toEquiv
  have hcard : Fintype.card (AdjoinRoot r) = p ^ 2 := by
    rw [Fintype.card_congr (AdjoinRoot.powerBasis hr0).basis.equivFun.toEquiv,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact congrArg (fun n => p ^ n) hdeg
  have hpow : (AdjoinRoot.root r) ^ (p ^ 2) = AdjoinRoot.root r := by
    rw [← hcard]
    exact FiniteField.pow_card _
  have haeval : aeval (AdjoinRoot.root r) ((X ^ (p ^ 2) - X) : (ZMod p)[X]) = 0 := by
    simp only [map_sub, aeval_X, map_pow, hpow, sub_self]
  have haevalr : aeval (AdjoinRoot.root r) r = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hmin_r : minpoly (ZMod p) (AdjoinRoot.root r) ∣ r := minpoly.dvd _ _ haevalr
  have hmin_X : minpoly (ZMod p) (AdjoinRoot.root r) ∣ X ^ (p ^ 2) - X :=
    minpoly.dvd _ _ haeval
  have hmin_nu : ¬ IsUnit (minpoly (ZMod p) (AdjoinRoot.root r)) := by
    intro hu
    have h1 : minpoly (ZMod p) (AdjoinRoot.root r) = 1 :=
      (minpoly.monic (IsIntegral.of_finite _ _)).isUnit_iff.mp hu
    have h2 := minpoly.natDegree_pos (IsIntegral.of_finite (ZMod p) (AdjoinRoot.root r))
    rw [h1, natDegree_one] at h2
    exact lt_irrefl 0 h2
  obtain ⟨s, hs⟩ := hmin_r
  have hr_dvd_min : r ∣ minpoly (ZMod p) (AdjoinRoot.root r) := by
    rcases hr.isUnit_or_isUnit hs with h | h
    · exact absurd h hmin_nu
    · obtain ⟨u, hu⟩ := h
      rw [← hu] at hs
      have hassoc : Associated (minpoly (ZMod p) (AdjoinRoot.root r)) r := ⟨u, hs.symm⟩
      obtain ⟨w, hw⟩ := hassoc.symm
      exact ⟨↑w, hw.symm⟩
  exact dvd_trans hr_dvd_min hmin_X

/-- **The root-exclusion machine.** If the monic transform of `q` has no
irreducible factor of degree `1` or `2` over `ZMod p`, then `q` has no
root in `K43`. -/
theorem no_root_in_K43 {q : ℤ[X]} (hq : q ≠ 0) {p : ℕ} (hp : p.Prime)
    (hM : ∀ r : (ZMod p)[X], Irreducible r →
      r ∣ (Mpoly q).map (Int.castRingHom (ZMod p)) →
      ¬ (r.natDegree = 1 ∨ r.natDegree = 2))
    (α : K43) (hα : aeval α q = 0) : False := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (1 < p) := ⟨hp.one_lt⟩
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  by_cases hn0 : q.natDegree = 0
  · have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hn0
    have hc0 : q.coeff 0 ≠ 0 := by
      intro h
      apply hq
      rw [hqC, h]
      simp
    rw [hqC, aeval_C, algebraMap_int_K43] at hα
    exact Int.cast_ne_zero.mpr hc0 hα
  · have hqn : 1 ≤ q.natDegree := Nat.one_le_iff_ne_zero.mpr hn0
    set β : K43 := (q.leadingCoeff : K43) * α
    have hβ0 : aeval β (Mpoly q) = 0 := by
      rw [Mpoly_aeval q hqn α, hα, mul_zero]
    have hβint : IsIntegral ℤ β := ⟨Mpoly q, Mpoly_monic q, hβ0⟩
    set F : ℤ[X] := minpoly ℤ β
    have hFmon : F.Monic := minpoly.monic hβint
    have hFdvd : F ∣ Mpoly q := minpoly.isIntegrallyClosed_dvd hβint hβ0
    have hF1 : 1 ≤ F.natDegree := minpoly.natDegree_pos hβint
    have hF2 : F.natDegree ≤ 2 := by
      have h1 : minpoly ℚ β = F.map (algebraMap ℤ ℚ) :=
        minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) hβint
      have h2 : (minpoly ℚ β).natDegree ≤ Module.finrank ℚ K43 :=
        minpoly.natDegree_le β
      rw [finrank_K43, h1, hFmon.natDegree_map] at h2
      exact h2
    obtain ⟨s, hs⟩ := hFdvd
    have hFbar_dvd : F.map (Int.castRingHom (ZMod p))
        ∣ (Mpoly q).map (Int.castRingHom (ZMod p)) :=
      ⟨s.map (Int.castRingHom (ZMod p)), by rw [hs, Polynomial.map_mul]⟩
    have hFbar_mon : (F.map (Int.castRingHom (ZMod p))).Monic := hFmon.map _
    have hFbar_0 : F.map (Int.castRingHom (ZMod p)) ≠ 0 := hFbar_mon.ne_zero
    have hFbar_deg : (F.map (Int.castRingHom (ZMod p))).natDegree = F.natDegree :=
      hFmon.natDegree_map _
    have hFbar_nu : ¬ IsUnit (F.map (Int.castRingHom (ZMod p))) := by
      intro hu
      have h1 : F.map (Int.castRingHom (ZMod p)) = 1 := hFbar_mon.isUnit_iff.mp hu
      rw [h1, natDegree_one] at hFbar_deg
      omega
    obtain ⟨r, hr_irr, hr_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hFbar_nu hFbar_0
    have hrdeg : r.natDegree = 1 ∨ r.natDegree = 2 := by
      have hle0 := natDegree_le_of_dvd hr_dvd hFbar_0
      rw [hFbar_deg] at hle0
      have hle : r.natDegree ≤ 2 := le_trans hle0 hF2
      have hge : 1 ≤ r.natDegree := by
        by_contra h
        push_neg at h
        have h0 : r.natDegree = 0 := Nat.lt_one_iff.mp h
        have hrC : r = C (r.coeff 0) := eq_C_of_natDegree_eq_zero h0
        have hc0 : r.coeff 0 ≠ 0 := by
          intro hcc
          apply hr_irr.ne_zero
          rw [hrC, hcc]
          simp
        exact hr_irr.not_isUnit (by
          rw [hrC]
          exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      omega
    exact hM r hr_irr (dvd_trans hr_dvd hFbar_dvd) hrdeg

/-- The machine fed by a Bézout identity: if
`A · (Mpoly q)̄ + B · (X^(p²) − X) = 1` over `(ZMod p)[X]`, then `q` has
no root in `K43`. -/
theorem no_root_in_K43_of_bezout {q : ℤ[X]} (hq : q ≠ 0) {p : ℕ} (hp : p.Prime)
    (A B : (ZMod p)[X])
    (hBez : A * (Mpoly q).map (Int.castRingHom (ZMod p)) + B * (X ^ (p ^ 2) - X) = 1)
    (α : K43) (hα : aeval α q = 0) : False := by
  refine no_root_in_K43 hq hp (fun r hr hrdvd hdeg => ?_) α hα
  have hrX : r ∣ X ^ (p ^ 2) - X := by
    rcases hdeg with h | h
    · exact dvd_X_pow_sub_X_of_natDegree_eq_one hp r hr h
    · exact dvd_X_pow_sub_X_of_natDegree_eq_two hp r hr h
  have hr1 : r ∣ 1 := by
    have h := dvd_add (dvd_mul_of_dvd_right hrdvd A) (dvd_mul_of_dvd_right hrX B)
    rwa [hBez] at h
  exact hr.not_isUnit (isUnit_of_dvd_one hr1)

end Towers.BSD
