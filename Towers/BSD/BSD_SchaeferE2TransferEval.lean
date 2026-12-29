/- # BSD_SchaeferE2TransferEval — G4 BRICK: the E2 transfer
   evaluation (T-MEP 2026-12-25 08:45 PST).

   Statement exact, probe, and price banked in
   READOUT-RECORD-2026-12-24 §J.7-CONT (G4 BRICK entry).
   Probe: TRUE on house data
   (E2TRANSFER-PROBE-2026-12-25.py: Res(f, f') = 475904,
   N(f'(θ)) = 475904, parities of f'(θ) at 11a/13a even,
   pinned legs (0,1,0,1), Λ*_pin = 0).
   Price ≤ 1,500; actual 741 lines, no raise.

   Main result `BSD_E2_transfer_eval_Q`: for a place `𝔮`
   and an E2 point `P` of the decomposition-group Kummer
   domain, the square class of the transfer of the
   E2-regularized compositum readout unit is the square
   class of `f'(θ) = 3θ² - 8θ - 16`, `f` the Schaefer
   cubic. Consumers: the (B+) E2 targets `par-E2` and
   `β-E2-pinned` (via `BSD_valuationParity_Q` /
   `BSD_LambdaStarPin_Q` of this class).

   Proof shape: the roots of `f` in `ℚ̄` are the values
   `4x(T)` for `T ∈ E[2]` nonzero. At the embedded root
   `r₀` the readout value is `r_T - r₀` (case A) or the
   inverse product of the other differences (case B);
   the norm down to `L` is `f'(θ)` in case A (minimal
   polynomial of `θ' - θ` over `L` is the shifted
   quadratic with constant coefficient `f'(θ)`; no other
   root lies in `L`, by the tree's Vandermonde element),
   and in case B the value is already `f'(θ)⁻¹ ∈ L`,
   whose class equals the class of `f'(θ)` since the
   square-class group has exponent 2. -/

import Towers.BSD.BSD_SchaeferKummerEvalE2
import Towers.BSD.BSD_SchaeferKummerComp
import Towers.BSD.BSD_SchaeferNormCompat
import Towers.BSD.BSD_SchaeferSUnitGen

namespace Towers.BSD

open Polynomial

/-- The Schaefer cubic over `ℚ̄`, as a mapped polynomial. -/
noncomputable def BSD_cubicK_Q : BSD_KbarQ[X] :=
  BSD_SchaeferCubic_Q.map (algebraMap ℚ BSD_KbarQ)

theorem BSD_cubicK_monic_Q : BSD_cubicK_Q.Monic :=
  BSD_SchaeferCubic_monic_Q.map _

theorem BSD_cubicK_natDegree_Q : BSD_cubicK_Q.natDegree = 3 := by
  rw [BSD_cubicK_Q, natDegree_map, BSD_SchaeferCubic_natDegree_Q]

/-- The mapped cubic in explicit form. -/
theorem BSD_cubicK_eq_Q :
    BSD_cubicK_Q = X ^ 3 - 4 * X ^ 2 - 16 * X - 112 := by
  rw [BSD_cubicK_Q, BSD_SchaeferCubic_Q]
  simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_ofNat]

open Classical in
/-- The root set of the cubic is the finset of roots of
    the mapped cubic. -/
theorem BSD_rootSet_eq_Q :
    BSD_SchaeferCubic_Q.rootSet BSD_KbarQ
      = ↑(BSD_cubicK_Q.roots.toFinset) := by
  classical
  rw [Polynomial.rootSet_def]
  rfl

open Classical in
/-- The roots of the mapped cubic are exactly `3` as a
    finset. -/
theorem BSD_cubicK_roots_toFinset_card_Q :
    BSD_cubicK_Q.roots.toFinset.card = 3 := by
  classical
  have h := BSD_rootSet_card_Q
  simp_rw [Polynomial.rootSet_def, Finset.coe_sort_coe,
    Fintype.card_coe] at h
  exact h

/-- The roots of the mapped cubic, counted with
    multiplicity: exactly `3`. -/
theorem BSD_cubicK_roots_card_Q :
    Multiset.card BSD_cubicK_Q.roots = 3 := by
  classical
  have h4 : Multiset.card BSD_cubicK_Q.roots ≤ 3 := by
    have hle := BSD_cubicK_Q.card_roots'
    rw [BSD_cubicK_natDegree_Q] at hle
    exact hle
  have h5 : BSD_cubicK_Q.roots.toFinset.card
      ≤ Multiset.card BSD_cubicK_Q.roots :=
    Multiset.toFinset_card_le _
  rw [BSD_cubicK_roots_toFinset_card_Q] at h5
  omega

open Classical in
/-- The roots of the mapped cubic are pairwise distinct:
    the roots multiset is the root finset itself. -/
theorem BSD_cubicK_roots_eq_Q :
    BSD_cubicK_Q.roots = BSD_cubicK_Q.roots.toFinset.val := by
  classical
  refine (Multiset.eq_of_le_of_card_le
    (s := BSD_cubicK_Q.roots.toFinset.val)
    (t := BSD_cubicK_Q.roots) ?_ ?_).symm
  · rw [Multiset.toFinset_val]
    exact Multiset.dedup_le _
  · show Multiset.card BSD_cubicK_Q.roots
      ≤ BSD_cubicK_Q.roots.toFinset.card
    rw [BSD_cubicK_roots_toFinset_card_Q,
      BSD_cubicK_roots_card_Q]

open Classical in
/-- **The root factorization**: the mapped cubic is the
    product of `(X - r)` over its root finset. -/
theorem BSD_cubicK_eq_prod_Q :
    BSD_cubicK_Q
      = ∏ r ∈ BSD_cubicK_Q.roots.toFinset, (X - C r) := by
  classical
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    BSD_cubicK_monic_Q (by rw [BSD_cubicK_roots_card_Q,
      BSD_cubicK_natDegree_Q])
  rw [BSD_cubicK_roots_eq_Q] at h
  exact h.symm

open Classical in
/-- Membership in the root finset is the root-set
    membership used across the tree. -/
theorem BSD_root_mem_toFinset_Q (r : BSD_KbarQ) :
    r ∈ BSD_cubicK_Q.roots.toFinset
      ↔ r ∈ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ := by
  classical
  rw [BSD_rootSet_eq_Q, Finset.mem_coe]

open Classical in
/-- Every root of the cubic in `ℚ̄` satisfies the expanded
    cubic equation. -/
theorem BSD_root_cube_Q (r : BSD_KbarQ)
    (hr : r ∈ BSD_cubicK_Q.roots.toFinset) :
    r ^ 3 = 4 * r ^ 2 + 16 * r + 112 := by
  have h := BSD_schaeferRoot_aeval_of_mem_Q r
    ((BSD_root_mem_toFinset_Q r).mp hr)
  rw [BSD_SchaeferCubic_Q] at h
  simp only [map_sub, map_pow, map_mul, Polynomial.aeval_X,
    map_ofNat] at h
  linear_combination h

open Classical in
/-- **(S1) The derivative product at a root**: the product
    of `(r - r')` over the other roots is the derivative
    value `3r² - 8r - 16`. -/
theorem BSD_derivProd_Q (r : BSD_SchaeferRootSet_Q) :
    ∏ r' ∈ Finset.univ \ {r}, (r.1 - r'.1)
      = 3 * r.1 ^ 2 - 8 * r.1 - 16 := by
  classical
  set F := BSD_cubicK_Q.roots.toFinset with hF
  have hrF : r.1 ∈ F := (BSD_root_mem_toFinset_Q r.1).mpr r.2
  have hcube := BSD_root_cube_Q r.1 hrF
  set g : BSD_KbarQ[X] :=
    X ^ 2 + C (r.1 - 4) * X + C (r.1 ^ 2 - 4 * r.1 - 16) with hg
  have hfac : (X - C r.1) * g = BSD_cubicK_Q := by
    have hC1 : C (r.1 - 4) = C r.1 - 4 := by
      simp [map_sub, map_ofNat]
    have hC2 : C (r.1 ^ 2 - 4 * r.1 - 16)
        = (C r.1) ^ 2 - 4 * C r.1 - 16 := by
      simp [map_sub, map_mul, map_pow, map_ofNat]
    have h1 : (X - C r.1) * g
        = X ^ 3 - 4 * X ^ 2 - 16 * X
          - ((C r.1) ^ 3 - 4 * (C r.1) ^ 2 - 16 * C r.1) := by
      rw [hg, hC1, hC2]
      ring
    have h2 : (C r.1) ^ 3 - 4 * (C r.1) ^ 2 - 16 * C r.1
        = C 112 := by
      have key : r.1 ^ 3 - 4 * r.1 ^ 2 - 16 * r.1 = 112 := by
        linear_combination hcube
      calc (C r.1) ^ 3 - 4 * (C r.1) ^ 2 - 16 * C r.1
          = C (r.1 ^ 3 - 4 * r.1 ^ 2 - 16 * r.1) := by
            simp only [map_sub, map_mul, map_pow, map_ofNat]
        _ = C 112 := by rw [key]
    rw [h1, h2, BSD_cubicK_eq_Q]
    simp [map_ofNat]
  have hprod : (∏ y ∈ F.erase r.1, (X - C y)) = g := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero r.1)
    rw [hfac, BSD_cubicK_eq_prod_Q]
    exact Finset.mul_prod_erase _ _ hrF
  have heval : (∏ y ∈ F.erase r.1, (r.1 - y))
      = 3 * r.1 ^ 2 - 8 * r.1 - 16 := by
    have e1 : (∏ y ∈ F.erase r.1, (X - C y)).eval r.1
        = ∏ y ∈ F.erase r.1, (r.1 - y) := by
      rw [Polynomial.eval_prod]
      apply Finset.prod_congr rfl
      intro y _
      simp [Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
    rw [hprod] at e1
    rw [← e1, hg]
    simp [Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hconv : ∏ r' ∈ Finset.univ \ {r}, (r.1 - r'.1)
      = ∏ y ∈ F.erase r.1, (r.1 - y) := by
    have himg : (Finset.univ \ {r}).image
        (fun r' : BSD_SchaeferRootSet_Q => r'.1)
        = F.erase r.1 := by
      ext y
      simp only [Finset.mem_image, Finset.mem_sdiff,
        Finset.mem_univ, Finset.mem_singleton, true_and,
        Finset.mem_erase]
      constructor
      · rintro ⟨r', hr'ne, rfl⟩
        exact ⟨fun h => hr'ne (Subtype.ext h),
          (BSD_root_mem_toFinset_Q _).mpr r'.2⟩
      · rintro ⟨hyne, hyF⟩
        exact ⟨⟨y, (BSD_root_mem_toFinset_Q y).mp hyF⟩,
          fun h => hyne (congrArg Subtype.val h), rfl⟩
    rw [← himg]
    exact (Finset.prod_image (fun x _ y _ hxy =>
      Subtype.ext hxy)).symm
  rw [hconv, heval]

open Classical in
/-- Two distinct roots determine the third, and the root
    finset is the triple of their values. -/
theorem BSD_rootSet_eq_three_Q (r s : BSD_SchaeferRootSet_Q)
    (h : r ≠ s) :
    ∃ t : BSD_SchaeferRootSet_Q, t ≠ r ∧ t ≠ s ∧
      BSD_cubicK_Q.roots.toFinset = {r.1, s.1, t.1} := by
  classical
  have hcard : (Finset.univ : Finset BSD_SchaeferRootSet_Q).card
      = 3 := by
    rw [Finset.card_univ, BSD_rootSet_card_Q]
  have h2 : ({r, s} : Finset BSD_SchaeferRootSet_Q).card = 2 :=
    Finset.card_pair h
  have hlt : ({r, s} : Finset BSD_SchaeferRootSet_Q).card
      < (Finset.univ : Finset BSD_SchaeferRootSet_Q).card := by
    omega
  obtain ⟨t, -, ht⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hlt
  have htr : t ≠ r := by
    intro hcon
    apply ht
    rw [hcon]
    simp
  have hts : t ≠ s := by
    intro hcon
    apply ht
    rw [hcon]
    simp
  refine ⟨t, htr, hts, ?_⟩
  have hsub : ({r.1, s.1, t.1} : Finset BSD_KbarQ)
      ⊆ BSD_cubicK_Q.roots.toFinset := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact (BSD_root_mem_toFinset_Q _).mpr r.2
    · exact (BSD_root_mem_toFinset_Q _).mpr s.2
    · exact (BSD_root_mem_toFinset_Q _).mpr t.2
  have hcard3 : ({r.1, s.1, t.1} : Finset BSD_KbarQ).card = 3 := by
    have hd1 : s.1 ∉ ({t.1} : Finset BSD_KbarQ) := by
      simp only [Finset.mem_singleton]
      exact fun hcon => hts (Subtype.ext hcon.symm)
    have hd2 : r.1 ∉ ({s.1, t.1} : Finset BSD_KbarQ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hcon => h (Subtype.ext hcon),
        fun hcon => htr (Subtype.ext hcon.symm)⟩
    have e1 := Finset.card_insert_of_notMem hd1
    have e2 := Finset.card_insert_of_notMem hd2
    rw [Finset.card_singleton] at e1
    omega
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [hcard3, BSD_cubicK_roots_toFinset_card_Q])).symm

open Classical in
/-- The root set as a `Set` is the triple of values of
    three pairwise distinct roots exhausting it. -/
theorem BSD_rootSet_eq_three_set_Q {a b c : BSD_KbarQ}
    (hfin : BSD_cubicK_Q.roots.toFinset = {a, b, c}) :
    BSD_SchaeferCubic_Q.rootSet BSD_KbarQ
      = {a, b, c} := by
  rw [BSD_rootSet_eq_Q, hfin]
  simp [Finset.coe_insert, Finset.coe_singleton]

/-- **(S3) No other root lies in `L`**: a root of the
    cubic in `ℚ̄` different from the embedded `θ` is not
    in the stem field `Lfield`. Via the tree's
    Vandermonde element, which lies outside the stem
    field (`BSD_vandermonde_Q`, and `BSD_stem_Q` is
    definitionally `BSD_Lfield_Q`). -/
theorem BSD_root_not_mem_Lfield_Q
    (s : BSD_SchaeferRootSet_Q) (hs : s ≠ BSD_root0OfEmb_Q) :
    s.1 ∉ BSD_Lfield_Q := by
  classical
  obtain ⟨t, htr, hts, hfin⟩ :=
    BSD_rootSet_eq_three_Q BSD_root0OfEmb_Q s hs.symm
  have hset := BSD_rootSet_eq_three_set_Q hfin
  have hab : (BSD_root0OfEmb_Q).1 ≠ s.1 :=
    fun h => hs (Subtype.ext h.symm)
  have hac : (BSD_root0OfEmb_Q).1 ≠ t.1 :=
    fun h => htr (Subtype.ext h.symm)
  have hbc : s.1 ≠ t.1 :=
    fun h => hts (Subtype.ext h.symm)
  obtain ⟨-, -, hz⟩ := BSD_vandermonde_Q
    (BSD_root0OfEmb_Q).1 s.1 t.1 hab hac hbc hset
  obtain ⟨e1, -, -⟩ := BSD_vieta_Q
    (BSD_root0OfEmb_Q).1 s.1 t.1 hab hac hbc hset
  intro hsL
  have hr0L : (BSD_root0OfEmb_Q).1 ∈ BSD_Lfield_Q := by
    apply AlgHom.mem_fieldRange.mpr
    exact ⟨BSD_SchaeferTheta_Q, BSD_root0OfEmb_val_Q.symm⟩
  have htval : t.1 = 4 - (BSD_root0OfEmb_Q).1 - s.1 := by
    linear_combination e1
  have htL : t.1 ∈ BSD_Lfield_Q := by
    rw [htval]
    have h4 : (algebraMap ℚ BSD_KbarQ) 4 ∈ BSD_Lfield_Q :=
      IntermediateField.algebraMap_mem _ _
    have h4' : (4 : BSD_KbarQ) = algebraMap ℚ BSD_KbarQ 4 :=
      (map_ofNat (algebraMap ℚ BSD_KbarQ) 4).symm
    rw [h4']
    exact BSD_Lfield_Q.sub_mem
      (BSD_Lfield_Q.sub_mem h4 hr0L) hsL
  have hzL : ((BSD_root0OfEmb_Q).1 - s.1)
      * ((BSD_root0OfEmb_Q).1 - t.1) * (s.1 - t.1) / 208
      ∈ BSD_Lfield_Q := by
    have h208 : (algebraMap ℚ BSD_KbarQ) 208
        ∈ BSD_Lfield_Q :=
      IntermediateField.algebraMap_mem _ _
    have h208' : (208 : BSD_KbarQ)
        = algebraMap ℚ BSD_KbarQ 208 :=
      (map_ofNat (algebraMap ℚ BSD_KbarQ) 208).symm
    rw [h208', div_eq_mul_inv]
    exact BSD_Lfield_Q.mul_mem
      (BSD_Lfield_Q.mul_mem
        (BSD_Lfield_Q.mul_mem
          (BSD_Lfield_Q.sub_mem hr0L hsL)
          (BSD_Lfield_Q.sub_mem hr0L htL))
        (BSD_Lfield_Q.sub_mem hsL htL))
      (BSD_Lfield_Q.inv_mem h208)
  exact hz hzL

/-- The quadratic factor of the cubic over `L` at the
    embedded root: `q = (f)/(X - θ)` with coefficients in
    `↥Lfield`. -/
noncomputable def BSD_qTheta_Q : (↥BSD_Lfield_Q)[X] :=
  X ^ 2 + C (BSD_LfieldEquiv_Q BSD_SchaeferTheta_Q - 4) * X
    + C ((BSD_LfieldEquiv_Q BSD_SchaeferTheta_Q) ^ 2
        - 4 * BSD_LfieldEquiv_Q BSD_SchaeferTheta_Q - 16)

/-- The shifted quadratic over `L`: `p_z(X) = q(X + θ)`,
    the minimal polynomial of `θ' - θ` over `L`. Its
    constant coefficient is `f'(θ)`. -/
noncomputable def BSD_pzTheta_Q : (↥BSD_Lfield_Q)[X] :=
  X ^ 2 + C (3 * BSD_LfieldEquiv_Q BSD_SchaeferTheta_Q - 4) * X
    + C (3 * (BSD_LfieldEquiv_Q BSD_SchaeferTheta_Q) ^ 2
        - 8 * BSD_LfieldEquiv_Q BSD_SchaeferTheta_Q - 16)

theorem BSD_LfieldEquiv_theta_coe_Q :
    algebraMap ↥BSD_Lfield_Q BSD_KbarQ
        (BSD_LfieldEquiv_Q BSD_SchaeferTheta_Q)
      = (BSD_root0OfEmb_Q).1 :=
  BSD_root0OfEmb_val_Q.symm

theorem BSD_LfieldEquiv_theta_val_Q :
    ((BSD_LfieldEquiv_Q BSD_SchaeferTheta_Q :
        ↥BSD_Lfield_Q) : BSD_KbarQ)
      = (BSD_root0OfEmb_Q).1 :=
  (BSD_LfieldEquiv_Q_val BSD_SchaeferTheta_Q).trans
    BSD_root0OfEmb_val_Q.symm

theorem BSD_qTheta_map_Q :
    BSD_qTheta_Q.map (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)
      = X ^ 2 + C ((BSD_root0OfEmb_Q).1 - 4) * X
        + C ((BSD_root0OfEmb_Q).1 ^ 2
            - 4 * (BSD_root0OfEmb_Q).1 - 16) := by
  simp [BSD_qTheta_Q, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_C,
    map_ofNat, BSD_LfieldEquiv_theta_val_Q]

theorem BSD_pzTheta_map_Q :
    BSD_pzTheta_Q.map (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)
      = X ^ 2 + C (3 * (BSD_root0OfEmb_Q).1 - 4) * X
        + C (3 * (BSD_root0OfEmb_Q).1 ^ 2
            - 8 * (BSD_root0OfEmb_Q).1 - 16) := by
  simp [BSD_pzTheta_Q, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_C,
    map_ofNat, BSD_LfieldEquiv_theta_val_Q]

theorem BSD_pzTheta_coeff_zero_Q :
    BSD_pzTheta_Q.coeff 0
      = 3 * (BSD_LfieldEquiv_Q BSD_SchaeferTheta_Q) ^ 2
        - 8 * BSD_LfieldEquiv_Q BSD_SchaeferTheta_Q - 16 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp [BSD_pzTheta_Q, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]

theorem BSD_pzTheta_natDegree_Q :
    BSD_pzTheta_Q.natDegree = 2 := by
  unfold BSD_pzTheta_Q
  compute_degree <;> norm_num

theorem BSD_pzTheta_monic_Q : BSD_pzTheta_Q.Monic := by
  unfold BSD_pzTheta_Q
  rw [add_assoc]
  apply Polynomial.monic_X_pow_add
  have hle : (C (3 * BSD_LfieldEquiv_Q BSD_SchaeferTheta_Q - 4)
        * X + C (3 * (BSD_LfieldEquiv_Q
            BSD_SchaeferTheta_Q) ^ 2
          - 8 * BSD_LfieldEquiv_Q BSD_SchaeferTheta_Q - 16) :
        (↥BSD_Lfield_Q)[X]).degree ≤ 1 := by
    compute_degree
  refine hle.trans_lt ?_
  norm_num

theorem BSD_pzTheta_ne_one_Q : BSD_pzTheta_Q ≠ 1 := by
  intro h
  have hnd := BSD_pzTheta_natDegree_Q
  rw [h] at hnd
  simp at hnd

/-- **(S4) Case A norm evaluation**: for a root
    `s ≠ r₀`, the norm down to `L` of `s.1 - r₀.1` is
    the embedded derivative value `f'(θ)`. -/
theorem BSD_normDown_sub_root0_Q (s : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q) :
    BSD_normDown_Q (s.1 - (BSD_root0OfEmb_Q).1)
      = BSD_LfieldEquiv_Q (3 * BSD_SchaeferTheta_Q ^ 2
          - 8 * BSD_SchaeferTheta_Q - 16) := by
  classical
  obtain ⟨t, htr, hts, hfin⟩ :=
    BSD_rootSet_eq_three_Q BSD_root0OfEmb_Q s hs.symm
  have hset := BSD_rootSet_eq_three_set_Q hfin
  have hab : (BSD_root0OfEmb_Q).1 ≠ s.1 :=
    fun h => hs (Subtype.ext h.symm)
  have hac : (BSD_root0OfEmb_Q).1 ≠ t.1 :=
    fun h => htr (Subtype.ext h.symm)
  have hbc : s.1 ≠ t.1 :=
    fun h => hts (Subtype.ext h.symm)
  obtain ⟨e1, e2, -⟩ := BSD_vieta_Q (BSD_root0OfEmb_Q).1
    s.1 t.1 hab hac hbc hset
  have hfac0 : (X - C (BSD_root0OfEmb_Q).1)
      * (BSD_qTheta_Q.map
          (algebraMap ↥BSD_Lfield_Q BSD_KbarQ))
      = BSD_cubicK_Q := by
    rw [BSD_qTheta_map_Q]
    have hcube := BSD_root_cube_Q (BSD_root0OfEmb_Q).1
      ((BSD_root_mem_toFinset_Q _).mpr (BSD_root0OfEmb_Q).2)
    have hC1 : C ((BSD_root0OfEmb_Q).1 - 4)
        = C (BSD_root0OfEmb_Q).1 - 4 := by
      simp [map_sub, map_ofNat]
    have hC2 : C ((BSD_root0OfEmb_Q).1 ^ 2
          - 4 * (BSD_root0OfEmb_Q).1 - 16)
        = (C (BSD_root0OfEmb_Q).1) ^ 2
          - 4 * C (BSD_root0OfEmb_Q).1 - 16 := by
      simp [map_sub, map_mul, map_pow, map_ofNat]
    have h1 : (X - C (BSD_root0OfEmb_Q).1)
        * (X ^ 2 + C ((BSD_root0OfEmb_Q).1 - 4) * X
          + C ((BSD_root0OfEmb_Q).1 ^ 2
            - 4 * (BSD_root0OfEmb_Q).1 - 16))
        = X ^ 3 - 4 * X ^ 2 - 16 * X
          - ((C (BSD_root0OfEmb_Q).1) ^ 3
            - 4 * (C (BSD_root0OfEmb_Q).1) ^ 2
            - 16 * C (BSD_root0OfEmb_Q).1) := by
      rw [hC1, hC2]
      ring
    have h2 : (C (BSD_root0OfEmb_Q).1) ^ 3
        - 4 * (C (BSD_root0OfEmb_Q).1) ^ 2
        - 16 * C (BSD_root0OfEmb_Q).1 = C 112 := by
      have key : (BSD_root0OfEmb_Q).1 ^ 3
          - 4 * (BSD_root0OfEmb_Q).1 ^ 2
          - 16 * (BSD_root0OfEmb_Q).1 = 112 := by
        linear_combination hcube
      calc (C (BSD_root0OfEmb_Q).1) ^ 3
            - 4 * (C (BSD_root0OfEmb_Q).1) ^ 2
            - 16 * C (BSD_root0OfEmb_Q).1
          = C ((BSD_root0OfEmb_Q).1 ^ 3
              - 4 * (BSD_root0OfEmb_Q).1 ^ 2
              - 16 * (BSD_root0OfEmb_Q).1) := by
            simp only [map_sub, map_mul, map_pow, map_ofNat]
        _ = C 112 := by rw [key]
    rw [h1, h2, BSD_cubicK_eq_Q]
    simp [map_ofNat]
  have hqKfact : BSD_qTheta_Q.map
        (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)
      = (X - C s.1) * (X - C t.1) := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero
      (BSD_root0OfEmb_Q).1)
    rw [hfac0, BSD_cubicK_eq_prod_Q, hfin,
      Finset.prod_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton,
          not_or]
        exact ⟨hab, hac⟩),
      Finset.prod_insert (by
        simp only [Finset.mem_singleton]
        exact hbc),
      Finset.prod_singleton]
  have hqe : (BSD_qTheta_Q.map
        (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)).eval s.1
      = 0 := by
    rw [hqKfact]
    simp [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
  have hqe2 : s.1 ^ 2 + ((BSD_root0OfEmb_Q).1 - 4) * s.1
      + ((BSD_root0OfEmb_Q).1 ^ 2 - 4 * (BSD_root0OfEmb_Q).1
        - 16) = 0 := by
    rw [← hqe, BSD_qTheta_map_Q]
    simp [Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
  have haeval : Polynomial.aeval
      (s.1 - (BSD_root0OfEmb_Q).1) BSD_pzTheta_Q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      BSD_pzTheta_map_Q]
    simp only [Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    linear_combination hqe2
  have hsum : s.1 + t.1 = 4 - (BSD_root0OfEmb_Q).1 := by
    linear_combination e1
  have hprod' : s.1 * t.1 = (BSD_root0OfEmb_Q).1 ^ 2
      - 4 * (BSD_root0OfEmb_Q).1 - 16 := by
    linear_combination e2 - (BSD_root0OfEmb_Q).1 * e1
  have hpzKfact : BSD_pzTheta_Q.map
        (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)
      = (X - C (s.1 - (BSD_root0OfEmb_Q).1))
        * (X - C (t.1 - (BSD_root0OfEmb_Q).1)) := by
    rw [BSD_pzTheta_map_Q]
    have hC1 : C (s.1 - (BSD_root0OfEmb_Q).1)
        + C (t.1 - (BSD_root0OfEmb_Q).1)
        = C (4 - 3 * (BSD_root0OfEmb_Q).1) := by
      rw [← map_add]
      congr 1
      linear_combination hsum
    have hC2 : C (s.1 - (BSD_root0OfEmb_Q).1)
        * C (t.1 - (BSD_root0OfEmb_Q).1)
        = C (3 * (BSD_root0OfEmb_Q).1 ^ 2
          - 8 * (BSD_root0OfEmb_Q).1 - 16) := by
      rw [← map_mul]
      congr 1
      linear_combination hprod'
        - (BSD_root0OfEmb_Q).1 * hsum
    have hexp : (X - C (s.1 - (BSD_root0OfEmb_Q).1))
        * (X - C (t.1 - (BSD_root0OfEmb_Q).1))
        = X ^ 2 - (C (s.1 - (BSD_root0OfEmb_Q).1)
            + C (t.1 - (BSD_root0OfEmb_Q).1)) * X
          + C (s.1 - (BSD_root0OfEmb_Q).1)
            * C (t.1 - (BSD_root0OfEmb_Q).1) := by ring
    rw [hexp, hC1, hC2]
    have hC3 : C (4 - 3 * (BSD_root0OfEmb_Q).1)
        = -C (3 * (BSD_root0OfEmb_Q).1 - 4) := by
      rw [← map_neg]
      congr 1
      ring
    rw [hC3]
    ring
  have hpz_irred : Irreducible BSD_pzTheta_Q := by
    rw [BSD_pzTheta_monic_Q.irreducible_iff_lt_natDegree_lt
      BSD_pzTheta_ne_one_Q]
    intro qd hqmon hqdeg hqdvd
    rw [BSD_pzTheta_natDegree_Q] at hqdeg
    have hqdeg1 : qd.natDegree = 1 := by
      simp only [Finset.mem_Ioc] at hqdeg
      omega
    set r : ↥BSD_Lfield_Q := -(qd.coeff 0) with hr
    have hqr : qd.eval r = 0 := by
      rw [hqmon.eq_X_add_C hqdeg1]
      simp [Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, hr]
    have hpr : BSD_pzTheta_Q.eval r = 0 := by
      obtain ⟨k, hk⟩ := hqdvd
      rw [hk]
      simp [Polynomial.eval_mul, hqr]
    have hprK : (BSD_pzTheta_Q.map
          (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)).eval
          (algebraMap ↥BSD_Lfield_Q BSD_KbarQ r) = 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply,
        hpr]
      exact map_zero _
    have hrK : algebraMap ↥BSD_Lfield_Q BSD_KbarQ r
        = (r : BSD_KbarQ) := rfl
    rw [hpzKfact, hrK] at hprK
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hprK
    have hrL : (r : BSD_KbarQ) ∈ BSD_Lfield_Q := r.2
    have hr0L : (BSD_root0OfEmb_Q).1 ∈ BSD_Lfield_Q :=
      AlgHom.mem_fieldRange.mpr
        ⟨BSD_SchaeferTheta_Q, BSD_root0OfEmb_val_Q.symm⟩
    rcases mul_eq_zero.mp hprK with h | h
    · have hθ' : s.1 = (r : BSD_KbarQ)
          + (BSD_root0OfEmb_Q).1 := by
        linear_combination -sub_eq_zero.mp h
      exact BSD_root_not_mem_Lfield_Q s hs
        (hθ'.symm ▸ BSD_Lfield_Q.add_mem hrL hr0L)
    · have hθ'' : t.1 = (r : BSD_KbarQ)
          + (BSD_root0OfEmb_Q).1 := by
        linear_combination -sub_eq_zero.mp h
      exact BSD_root_not_mem_Lfield_Q t htr
        (hθ''.symm ▸ BSD_Lfield_Q.add_mem hrL hr0L)
  have hz_int : IsIntegral ↥BSD_Lfield_Q
      (s.1 - (BSD_root0OfEmb_Q).1) :=
    ⟨BSD_pzTheta_Q, BSD_pzTheta_monic_Q, haeval⟩
  have hminpoly : minpoly ↥BSD_Lfield_Q
      (s.1 - (BSD_root0OfEmb_Q).1) = BSD_pzTheta_Q :=
    (minpoly.eq_of_irreducible_of_monic hpz_irred haeval
      BSD_pzTheta_monic_Q).symm
  have hnorm : Algebra.norm ↥BSD_Lfield_Q
      (⟨s.1 - (BSD_root0OfEmb_Q).1,
        IntermediateField.mem_adjoin_simple_self
          ↥BSD_Lfield_Q _⟩ :
        ↥(IntermediateField.adjoin ↥BSD_Lfield_Q
          {s.1 - (BSD_root0OfEmb_Q).1}))
      = 3 * (BSD_LfieldEquiv_Q BSD_SchaeferTheta_Q) ^ 2
        - 8 * BSD_LfieldEquiv_Q BSD_SchaeferTheta_Q - 16 := by
    have hpb := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
      (IntermediateField.adjoin.powerBasis hz_int)
    have hgen : (IntermediateField.adjoin.powerBasis
          hz_int).gen
        = (⟨s.1 - (BSD_root0OfEmb_Q).1,
            IntermediateField.mem_adjoin_simple_self
              ↥BSD_Lfield_Q _⟩ :
            ↥(IntermediateField.adjoin ↥BSD_Lfield_Q
              {s.1 - (BSD_root0OfEmb_Q).1})) := rfl
    have hmp : minpoly ↥BSD_Lfield_Q
        (IntermediateField.adjoin.powerBasis hz_int).gen
        = BSD_pzTheta_Q := by
      have h1 := minpoly.algHom_eq
        (IntermediateField.adjoin ↥BSD_Lfield_Q
          {s.1 - (BSD_root0OfEmb_Q).1}).val
        (IntermediateField.adjoin ↥BSD_Lfield_Q
          {s.1 - (BSD_root0OfEmb_Q).1}).val.injective
        (IntermediateField.adjoin.powerBasis hz_int).gen
      have h2 : minpoly ↥BSD_Lfield_Q
          (IntermediateField.adjoin.powerBasis
            hz_int).gen
          = minpoly ↥BSD_Lfield_Q
            (s.1 - (BSD_root0OfEmb_Q).1) := h1.symm
      exact h2.trans hminpoly
    rw [IntermediateField.adjoin.powerBasis_dim, hminpoly,
      BSD_pzTheta_natDegree_Q, hmp,
      BSD_pzTheta_coeff_zero_Q, hgen] at hpb
    simpa using hpb
  rw [BSD_normDown_eq_normOf_adjoin_Q]
  show Algebra.norm ↥BSD_Lfield_Q
      (⟨s.1 - (BSD_root0OfEmb_Q).1,
        IntermediateField.mem_adjoin_simple_self
          ↥BSD_Lfield_Q _⟩ :
        ↥(IntermediateField.adjoin ↥BSD_Lfield_Q
          {s.1 - (BSD_root0OfEmb_Q).1}))
    = BSD_LfieldEquiv_Q (3 * BSD_SchaeferTheta_Q ^ 2
        - 8 * BSD_SchaeferTheta_Q - 16)
  rw [hnorm]
  simp [map_sub, map_mul, map_pow, map_ofNat]

/-- The derivative value at `θ` is nonzero: otherwise
    the cubic would divide a quadratic over `ℚ`. -/
theorem BSD_fderiv_theta_ne_zero_Q :
    3 * BSD_SchaeferTheta_Q ^ 2 - 8 * BSD_SchaeferTheta_Q
      - 16 ≠ 0 := by
  intro h
  have hnd : (C 3 * X ^ 2 - C 8 * X - C 16 :
      ℚ[X]).natDegree = 2 := by
    compute_degree <;> norm_num
  have hdvd : BSD_SchaeferCubic_Q
      ∣ (C 3 * X ^ 2 - C 8 * X - C 16 : ℚ[X]) := by
    rw [← BSD_minpoly_theta_Q, minpoly.dvd_iff]
    simp only [map_sub, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, map_ofNat]
    exact h
  have hle := Polynomial.natDegree_le_of_dvd hdvd (by
    intro h0
    rw [h0] at hnd
    simp at hnd)
  rw [BSD_SchaeferCubic_natDegree_Q, hnd] at hle
  exact absurd hle (by norm_num)

/-- In the square-class group every class is its own
    inverse. -/
theorem BSD_SchaeferClassOf_inv_Q (a : BSD_SchaeferL_Qˣ) :
    BSD_SchaeferClassOf_Q a⁻¹ = BSD_SchaeferClassOf_Q a := by
  show (QuotientGroup.mk a⁻¹ :
      BSD_SchaeferL_Qˣ ⧸ BSD_SchaeferSqSub_Q)
    = QuotientGroup.mk a
  rw [QuotientGroup.eq, inv_inv]
  exact BSD_SchaeferSq_mem_Q a

open Classical in
/-- **(S7) The G4 brick: the E2 transfer evaluation.**
    The class of the transfer of the E2-regularized
    compositum readout unit is the class of `f'(θ)`. -/
theorem BSD_E2_transfer_eval_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0) :
    BSD_SchaeferClassOf_Q (BSD_transferComp_Q 𝔮
        (BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2))
      = BSD_SchaeferClassOf_Q (Units.mk0
          (3 * BSD_SchaeferTheta_Q ^ 2
            - 8 * BSD_SchaeferTheta_Q - 16)
          BSD_fderiv_theta_ne_zero_Q) := by
  classical
  have hval : ((BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2 :
        (↥(BSD_compositum_Q 𝔮))ˣ) :
        ↥(BSD_compositum_Q 𝔮)).1
      = BSD_readoutFunE2_Q (BSD_decompGroup_Q 𝔮.1) P hP hP2
          BSD_root0OfEmb_Q := rfl
  have htval : ((BSD_transferComp_Q 𝔮
        (BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2) :
        BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
      = BSD_LfieldEquiv_Q.symm (BSD_normDown_Q
          (BSD_readoutFunE2_Q (BSD_decompGroup_Q 𝔮.1) P hP
            hP2 BSD_root0OfEmb_Q)) := by
    rw [BSD_transferComp_val, hval]
  by_cases hcase : BSD_root0OfEmb_Q
      = BSD_rootAtDomain_Q (BSD_decompGroup_Q 𝔮.1) P hP hP2
  · -- CASE B: r₀ = r_T; the value is f'(θ₀)⁻¹.
    have hfun : BSD_readoutFunE2_Q (BSD_decompGroup_Q 𝔮.1)
          P hP hP2 BSD_root0OfEmb_Q
        = (BSD_schaeferEmb0_Q
            (3 * BSD_SchaeferTheta_Q ^ 2
              - 8 * BSD_SchaeferTheta_Q - 16))⁻¹ := by
      rw [BSD_readoutFunE2_apply_Q, if_pos hcase]
      congr 1
      have hx : 4 * BSD_pointX_Q P.1
          = (BSD_root0OfEmb_Q).1 := by
        rw [← BSD_rootAtDomain_val_Q (BSD_decompGroup_Q 𝔮.1)
          P hP hP2]
        exact congrArg Subtype.val hcase.symm
      rw [hx, ← hcase, BSD_derivProd_Q]
      simp [map_sub, map_mul, map_pow, map_ofNat,
        BSD_root0OfEmb_val_Q]
    have hnorm : BSD_normDown_Q (BSD_readoutFunE2_Q
          (BSD_decompGroup_Q 𝔮.1) P hP hP2
          BSD_root0OfEmb_Q)
        = BSD_LfieldEquiv_Q (3 * BSD_SchaeferTheta_Q ^ 2
            - 8 * BSD_SchaeferTheta_Q - 16)⁻¹ := by
      rw [hfun, ← map_inv₀ BSD_schaeferEmb0_Q,
        BSD_normDown_of_Lfield]
    have hunit : BSD_transferComp_Q 𝔮
          (BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2)
        = (Units.mk0 (3 * BSD_SchaeferTheta_Q ^ 2
              - 8 * BSD_SchaeferTheta_Q - 16)
            BSD_fderiv_theta_ne_zero_Q)⁻¹ := by
      apply Units.ext
      rw [htval, hnorm]
      simp [AlgEquiv.symm_apply_apply,
        Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [hunit, BSD_SchaeferClassOf_inv_Q]
  · -- CASE A: r₀ ≠ r_T; the value is r_T.1 - r₀.1.
    have hfun : BSD_readoutFunE2_Q (BSD_decompGroup_Q 𝔮.1)
          P hP hP2 BSD_root0OfEmb_Q
        = (BSD_rootAtDomain_Q (BSD_decompGroup_Q 𝔮.1) P hP
            hP2).1 - (BSD_root0OfEmb_Q).1 := by
      rw [BSD_readoutFunE2_apply_Q, if_neg hcase,
        BSD_rootAtDomain_val_Q]
    have hnorm := BSD_normDown_sub_root0_Q
      (BSD_rootAtDomain_Q (BSD_decompGroup_Q 𝔮.1) P hP hP2)
      (fun h => hcase h.symm)
    have hunit : BSD_transferComp_Q 𝔮
          (BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2)
        = Units.mk0 (3 * BSD_SchaeferTheta_Q ^ 2
              - 8 * BSD_SchaeferTheta_Q - 16)
            BSD_fderiv_theta_ne_zero_Q := by
      apply Units.ext
      rw [htval, hfun, hnorm]
      simp [AlgEquiv.symm_apply_apply, Units.val_mk0]
    rw [hunit]

end Towers.BSD
