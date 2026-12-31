import Towers.BSD.BSD_HMW_Step2a_InertiaFixesE2
import Towers.BSD.BSD_HMW_Step2a_FiniteBridgeImage
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

namespace Towers.BSD

open scoped Pointwise

noncomputable section

open Classical in
/-- **B5-(A′) deliverable 1 — projective representation.** A triple
    `(X, Y, Z)` of integral elements represents a point `R` when, in
    `BSD_Kbar43`, it is the scaled projective triple `(2x, 2y, 1)` up to a
    common factor; the point at infinity is represented by `(0, Y, 0)` with
    `Y ≠ 0`. -/
def BSD_projRepresents (X Y Z : BSD_IntClosureK) (R : BSD_E143Points BSD_Kbar43) : Prop :=
  if R = 0 then
    (X : BSD_Kbar43) = 0 ∧ (Z : BSD_Kbar43) = 0 ∧ Y ≠ 0
  else
    (Z : BSD_Kbar43) * (2 * BSD_xCoord R) = (X : BSD_Kbar43) ∧
      (Z : BSD_Kbar43) * (2 * BSD_yCoord R) = (Y : BSD_Kbar43)



open IsDedekindDomain in
/-- **Scaling at one prime of a finite level.** Given a nonzero prime `P0`
    of `𝓞 M` and two elements `u v : M`, there is a triple `(Z, X, Y)` of
    `𝓞 M` with `Z * u = X`, `Z * v = Y` in `M`, not all three in `P0`:
    scale by a uniformizer power so the three values `λ, λu, λv` are
    `P0`-integral with one a unit, then clear the finitely many remaining
    denominators with a factor outside `P0`. -/
theorem BSD_scaled_triple_at_prime {M : IntermediateField BSD_K43 BSD_Kbar43}
    [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    {P0 : Ideal (NumberField.RingOfIntegers M)} (hP0 : P0.IsPrime) (hP0ne : P0 ≠ ⊥)
    (u v : M) :
    ∃ Z X Y : NumberField.RingOfIntegers M,
      (Z : M) * u = (X : M) ∧ (Z : M) * v = (Y : M) ∧
        ¬ (X ∈ P0 ∧ Y ∈ P0 ∧ Z ∈ P0) := by
  classical
  set hv : HeightOneSpectrum (NumberField.RingOfIntegers M) := ⟨P0, hP0, hP0ne⟩ with hhv
  obtain ⟨π, hπ⟩ := hv.valuation_exists_uniformizer M
  have hπ0 : π ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (by rw [hπ]; exact WithZero.exp_ne_zero)
  -- the log-valuation of `w`, and the balancing exponent
  set L : M → ℤ := fun w => WithZero.log (hv.valuation M w) with hL
  set n : ℤ := max 0 (max (L u) (L v)) with hn
  have hn0 : 0 ≤ n := le_max_left _ _
  have hLu : L u ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hLv : L v ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hL1 : L 1 ≤ n := by
    have : L 1 = 0 := by simp [hL]
    rw [this]; exact hn0
  set lam : M := π ^ n.toNat with hlam
  have hlam_val : hv.valuation M lam = WithZero.exp (-n) := by
    rw [hlam, map_pow, hπ]
    simp [Int.toNat_of_nonneg hn0]
  have hval_le : ∀ w : M, L w ≤ n → hv.valuation M (lam * w) ≤ 1 := by
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0, mul_zero, map_zero]; exact zero_le_one
    · have hvw : hv.valuation M w ≠ 0 := (Valuation.ne_zero_iff _).mpr hw0
      have e1 : hv.valuation M w = WithZero.exp (L w) := (WithZero.exp_log hvw).symm
      have h1 : hv.valuation M (lam * w) = WithZero.exp (-n + L w) := by
        rw [map_mul, hlam_val, e1, ← WithZero.exp_add]
      rw [h1]
      have h2 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 := (WithZero.exp_zero).symm
      rw [h2, WithZero.exp_le_exp]
      have : -n + L w ≤ 0 := by linarith
      exact this
  have hval_eq : ∀ w : M, w ≠ 0 → L w = n → hv.valuation M (lam * w) = 1 := by
    intro w hw0 hw
    have hvw : hv.valuation M w ≠ 0 := (Valuation.ne_zero_iff _).mpr hw0
    have e1 : hv.valuation M w = WithZero.exp (L w) := (WithZero.exp_log hvw).symm
    have h1 : hv.valuation M (lam * w) = WithZero.exp (-n + L w) := by
      rw [map_mul, hlam_val, e1, ← WithZero.exp_add]
    rw [h1, hw]
    simp
  -- clear denominators of `λ, λu, λv` at `P0`, with denominators outside `P0`
  obtain ⟨nlam, dlam, hlamrep⟩ :=
    hv.exists_primeCompl_mul_eq_of_integer lam (by simpa using hval_le 1 hL1)
  obtain ⟨nu, du, hurep⟩ :=
    hv.exists_primeCompl_mul_eq_of_integer (lam * u) (hval_le u hLu)
  obtain ⟨nv, dv, hvrep⟩ :=
    hv.exists_primeCompl_mul_eq_of_integer (lam * v) (hval_le v hLv)
  have hlamrep' : lam * (dlam.1 : M) = (nlam : M) := hlamrep
  have hurep' : (lam * u) * (du.1 : M) = (nu : M) := hurep
  have hvrep' : (lam * v) * (dv.1 : M) = (nv : M) := hvrep
  have hdlam : dlam.1 ∉ P0 := dlam.2
  have hdu : du.1 ∉ P0 := du.2
  have hdv : dv.1 ∉ P0 := dv.2
  set s : NumberField.RingOfIntegers M := dlam.1 * du.1 * dv.1 with hs
  have hsnot : s ∉ P0 := by
    intro hsm
    have h12 : dlam.1 * du.1 ∉ P0 := by
      intro h
      rcases (Ideal.isPrime_iff.mp hP0).2 h with h' | h' <;> contradiction
    rcases (Ideal.isPrime_iff.mp hP0).2 hsm with h' | h'
    · exact h12 h'
    · exact hdv h'
  refine ⟨du.1 * dv.1 * nlam, dlam.1 * dv.1 * nu, dlam.1 * du.1 * nv, ?_, ?_, ?_⟩
  · -- (Z : M) * u = X
    have r1 : (nlam : M) = lam * (dlam.1 : M) := hlamrep'.symm
    have r2 : (nu : M) = (lam * u) * (du.1 : M) := hurep'.symm
    push_cast [r1, r2]
    ring
  · have r1 : (nlam : M) = lam * (dlam.1 : M) := hlamrep'.symm
    have r2 : (nv : M) = (lam * v) * (dv.1 : M) := hvrep'.symm
    push_cast [r1, r2]
    ring
  · -- not all three in P0: their valuations are those of `λ, λu, λv`
    have hsval : hv.valuation M (s : M) = 1 := by
      have h := hv.intValuation_eq_one_iff.mpr hsnot
      rw [← hv.valuation_of_algebraMap (K := M) s] at h
      exact h
    have hZv : hv.valuation M ((du.1 * dv.1 * nlam : NumberField.RingOfIntegers M) : M)
        = hv.valuation M lam := by
      have e : ((du.1 * dv.1 * nlam : NumberField.RingOfIntegers M) : M) = (s : M) * lam := by
        rw [hs]
        push_cast [hlamrep'.symm]
        ring
      rw [e, map_mul, hsval, one_mul]
    have hXv : hv.valuation M ((dlam.1 * dv.1 * nu : NumberField.RingOfIntegers M) : M)
        = hv.valuation M (lam * u) := by
      have e : ((dlam.1 * dv.1 * nu : NumberField.RingOfIntegers M) : M)
          = (s : M) * (lam * u) := by
        rw [hs]
        push_cast [hurep'.symm]
        ring
      rw [e, map_mul, hsval, one_mul]
    have hYv : hv.valuation M ((dlam.1 * du.1 * nv : NumberField.RingOfIntegers M) : M)
        = hv.valuation M (lam * v) := by
      have e : ((dlam.1 * du.1 * nv : NumberField.RingOfIntegers M) : M)
          = (s : M) * (lam * v) := by
        rw [hs]
        push_cast [hvrep'.symm]
        ring
      rw [e, map_mul, hsval, one_mul]
    intro hmem
    have hlt : ∀ {a : NumberField.RingOfIntegers M}, a ∈ P0 →
        hv.valuation M (a : M) < 1 := by
      intro a ha
      have h := (hv.valuation_lt_one_iff_mem (K := M) a).mpr ha
      exact h
    have hncases : n = 0 ∨ n = L u ∨ n = L v := by
      have h1 : max (0 : ℤ) (max (L u) (L v)) = 0 ∨
          max (0 : ℤ) (max (L u) (L v)) = max (L u) (L v) := max_choice _ _
      have h2 : max (L u) (L v) = L u ∨ max (L u) (L v) = L v := max_choice _ _
      rcases h1 with h | h
      · exact Or.inl h
      · rcases h2 with h2' | h2'
        · exact Or.inr (Or.inl (h.trans h2'))
        · exact Or.inr (Or.inr (h.trans h2'))
    rcases hncases with hn0' | hnLu | hnLv
    · have hlam1 : hv.valuation M lam = 1 := by
        rw [hn0'] at hlam_val
        simpa using hlam_val
      have hcon := hlt hmem.2.2
      rw [hZv, hlam1] at hcon
      exact lt_irrefl _ hcon
    · by_cases hu0 : u = 0
      · have hLu0 : L u = 0 := by simp [hL, hu0]
        rw [hLu0] at hnLu
        have hlam1 : hv.valuation M lam = 1 := by
          rw [hnLu] at hlam_val
          simpa using hlam_val
        have hcon := hlt hmem.2.2
        rw [hZv, hlam1] at hcon
        exact lt_irrefl _ hcon
      · have heq1 : hv.valuation M (lam * u) = 1 := hval_eq u hu0 hnLu.symm
        have hcon := hlt hmem.1
        rw [hXv, heq1] at hcon
        exact lt_irrefl _ hcon
    · by_cases hv0 : v = 0
      · have hLv0 : L v = 0 := by simp [hL, hv0]
        rw [hLv0] at hnLv
        have hlam1 : hv.valuation M lam = 1 := by
          rw [hnLv] at hlam_val
          simpa using hlam_val
        have hcon := hlt hmem.2.2
        rw [hZv, hlam1] at hcon
        exact lt_irrefl _ hcon
      · have heq1 : hv.valuation M (lam * v) = 1 := hval_eq v hv0 hnLv.symm
        have hcon := hlt hmem.2.1
        rw [hYv, heq1] at hcon
        exact lt_irrefl _ hcon

/-- **Transport of a scaled triple.** A scaled triple at a finite Galois
    level `M`, for the scaled coordinates of a nonzero point `R`, transports
    along `BSD_intClosureEmbed M` to a projective representation of `R` at
    the top level, and non-membership in the contracted prime transports to
    non-membership in `𝔓t`. -/
theorem BSD_projRepresents_exists_of_scaled {M : IntermediateField BSD_K43 BSD_Kbar43}
    [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    {𝔓t : Ideal BSD_IntClosureK} {R : BSD_E143Points BSD_Kbar43} (hR : R ≠ 0)
    {uM vM : M} (hu : (uM : BSD_Kbar43) = 2 * BSD_xCoord R)
    (hv : (vM : BSD_Kbar43) = 2 * BSD_yCoord R)
    {Z X Y : NumberField.RingOfIntegers M}
    (hZu : (Z : M) * uM = (X : M)) (hZv : (Z : M) * vM = (Y : M))
    (hnot : ¬ (X ∈ BSD_contractedPrimeM M 𝔓t ∧ Y ∈ BSD_contractedPrimeM M 𝔓t ∧
      Z ∈ BSD_contractedPrimeM M 𝔓t)) :
    ∃ X' Y' Z' : BSD_IntClosureK, BSD_projRepresents X' Y' Z' R ∧
      ¬ (X' ∈ 𝔓t ∧ Y' ∈ 𝔓t ∧ Z' ∈ 𝔓t) := by
  refine ⟨BSD_intClosureEmbed M X, BSD_intClosureEmbed M Y, BSD_intClosureEmbed M Z,
    ?_, ?_⟩
  · rw [BSD_projRepresents, ite_eq_right hR]
    constructor
    · have key : algebraMap M BSD_Kbar43 ((Z : M) * uM)
          = algebraMap M BSD_Kbar43 (X : M) := by rw [hZu]
      rw [map_mul] at key
      rwa [← BSD_intClosureEmbed_coe, IntermediateField.algebraMap_apply, hu,
        ← BSD_intClosureEmbed_coe] at key
    · have key : algebraMap M BSD_Kbar43 ((Z : M) * vM)
          = algebraMap M BSD_Kbar43 (Y : M) := by rw [hZv]
      rw [map_mul] at key
      rwa [← BSD_intClosureEmbed_coe, IntermediateField.algebraMap_apply, hv,
        ← BSD_intClosureEmbed_coe] at key
  · intro h
    exact hnot ⟨Ideal.mem_comap.mpr h.1, Ideal.mem_comap.mpr h.2.1,
      Ideal.mem_comap.mpr h.2.2⟩

/-- **B5-(A′) deliverable 2 — normalized projective triples exist.** For
    every prime `𝔓t` of `BSD_IntClosureK` and every point `R`, some triple
    representing `R` is not wholly contained in `𝔓t`. At `𝔓t = ⊥` any
    nonzero common denominator at a finite level does; at `𝔓t ≠ ⊥` the
    finite level is chosen to contain a nonzero element of `𝔓t` (so the
    contracted prime is nonzero) and `BSD_scaled_triple_at_prime` applies. -/
theorem BSD_projRepresents_exists {𝔓t : Ideal BSD_IntClosureK} (h𝔓t : 𝔓t.IsPrime)
    (R : BSD_E143Points BSD_Kbar43) :
    ∃ X Y Z : BSD_IntClosureK, BSD_projRepresents X Y Z R ∧
      ¬ (X ∈ 𝔓t ∧ Y ∈ 𝔓t ∧ Z ∈ 𝔓t) := by
  classical
  by_cases hR : R = 0
  · refine ⟨0, 1, 0, ?_, ?_⟩
    · rw [BSD_projRepresents, ite_eq_left hR]
      exact ⟨rfl, rfl, one_ne_zero⟩
    · intro h
      exact h𝔓t.ne_top' (Ideal.eq_top_of_isUnit_mem 𝔓t h.2.1 isUnit_one)
  · -- the scaled coordinates of `R`
    set u : BSD_Kbar43 := 2 * BSD_xCoord R with hu
    set v : BSD_Kbar43 := 2 * BSD_yCoord R with hv
    by_cases hbot : 𝔓t = ⊥
    · -- any nonzero common denominator at a finite level
      set M0 : IntermediateField BSD_K43 BSD_Kbar43 :=
        IntermediateField.adjoin BSD_K43 {u, v} with hM0
      set M : IntermediateField BSD_K43 BSD_Kbar43 :=
        IntermediateField.normalClosure BSD_K43 ↥M0 BSD_Kbar43 with hM
      haveI : FiniteDimensional BSD_K43 M := inferInstance
      haveI : IsGalois BSD_K43 M := inferInstance
      have huM : u ∈ M :=
        IntermediateField.le_normalClosure M0
          (IntermediateField.subset_adjoin BSD_K43 _ (Set.mem_insert u {v}))
      have hvM : v ∈ M :=
        IntermediateField.le_normalClosure M0
          (IntermediateField.subset_adjoin BSD_K43 _ (Set.mem_insert_of_mem u (Set.mem_singleton v)))
      obtain ⟨⟨au, bu⟩, hu'⟩ :=
        IsLocalization.surj (nonZeroDivisors (NumberField.RingOfIntegers M)) (⟨u, huM⟩ : M)
      obtain ⟨⟨av, bv⟩, hv'⟩ :=
        IsLocalization.surj (nonZeroDivisors (NumberField.RingOfIntegers M)) (⟨v, hvM⟩ : M)
      have hu'' : (⟨u, huM⟩ : M) * (bu.1 : M) = (au : M) := hu'
      have hv'' : (⟨v, hvM⟩ : M) * (bv.1 : M) = (av : M) := hv'
      have hbu0 : bu.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp bu.2
      have hbv0 : bv.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp bv.2
      refine BSD_projRepresents_exists_of_scaled (uM := (⟨u, huM⟩ : M)) (vM := (⟨v, hvM⟩ : M)) hR hu hv
        (Z := bu.1 * bv.1) (X := bv.1 * au) (Y := bu.1 * av) ?_ ?_ ?_
      · push_cast
        linear_combination (bv.1 : M) * hu''
      · push_cast
        linear_combination (bu.1 : M) * hv''
      · intro h
        have hZ : BSD_intClosureEmbed M (bu.1 * bv.1) = 0 := by
          have hmem : bu.1 * bv.1 ∈ BSD_contractedPrimeM M 𝔓t := h.2.2
          rw [hbot] at hmem
          have : BSD_intClosureEmbed M (bu.1 * bv.1) ∈ (⊥ : Ideal BSD_IntClosureK) := hmem
          exact Ideal.mem_bot.mp this
        have hZ0 : bu.1 * bv.1 = 0 :=
          BSD_intClosureEmbed_injective M (by rw [hZ, map_zero])
        exact hbu0 ((mul_eq_zero.mp hZ0).resolve_right hbv0)
    · -- a nonzero element of `𝔓t`, adjoined so the contraction is nonzero
      obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff (p := 𝔓t)).mp hbot
      set M0 : IntermediateField BSD_K43 BSD_Kbar43 :=
        IntermediateField.adjoin BSD_K43 {u, v, (z : BSD_Kbar43)} with hM0
      set M : IntermediateField BSD_K43 BSD_Kbar43 :=
        IntermediateField.normalClosure BSD_K43 ↥M0 BSD_Kbar43 with hM
      haveI : FiniteDimensional BSD_K43 M := inferInstance
      haveI : IsGalois BSD_K43 M := inferInstance
      haveI : 𝔓t.IsPrime := h𝔓t
      have huM : u ∈ M :=
        IntermediateField.le_normalClosure M0
          (IntermediateField.subset_adjoin BSD_K43 _ (Set.mem_insert u {v, (z : BSD_Kbar43)}))
      have hvM : v ∈ M :=
        IntermediateField.le_normalClosure M0
          (IntermediateField.subset_adjoin BSD_K43 _
            (Set.mem_insert_of_mem u (Set.mem_insert v {(z : BSD_Kbar43)})))
      have hzM : (z : BSD_Kbar43) ∈ M :=
        IntermediateField.le_normalClosure M0
          (IntermediateField.subset_adjoin BSD_K43 _
            (Set.mem_insert_of_mem u (Set.mem_insert_of_mem v (Set.mem_singleton (z : BSD_Kbar43)))))
      -- the corresponding integer of `𝓞 M`, lying in the contracted prime
      have hzint : IsIntegral ℤ (⟨(z : BSD_Kbar43), hzM⟩ : M) :=
        (isIntegral_algebraMap_iff (R := ℤ) (A := ↥M) (B := BSD_Kbar43)).mp (by
          rw [IntermediateField.algebraMap_apply]
          exact z.2)
      set zInt : NumberField.RingOfIntegers M :=
        ⟨⟨(z : BSD_Kbar43), hzM⟩, (mem_integralClosure_iff ℤ M).mpr hzint⟩ with hzInt
      have hzz : BSD_intClosureEmbed M zInt = z := by
        apply Subtype.ext
        rw [BSD_intClosureEmbed_coe, IntermediateField.algebraMap_apply, hzInt]
        rfl
      have hzInt0 : zInt ≠ 0 := by
        intro h
        apply hz0
        calc z = BSD_intClosureEmbed M zInt := hzz.symm
          _ = BSD_intClosureEmbed M 0 := by rw [h]
          _ = 0 := map_zero _
      have hP0ne : BSD_contractedPrimeM M 𝔓t ≠ ⊥ := by
        intro hbot'
        apply hzInt0
        have hmem : zInt ∈ BSD_contractedPrimeM M 𝔓t := by
          show BSD_intClosureEmbed M zInt ∈ 𝔓t
          rw [hzz]
          exact hz
        rw [hbot'] at hmem
        exact Ideal.mem_bot.mp hmem
      obtain ⟨Z, X, Y, hZu, hZv, hnot⟩ :=
        BSD_scaled_triple_at_prime inferInstance hP0ne (⟨u, huM⟩ : M) (⟨v, hvM⟩ : M)
      exact BSD_projRepresents_exists_of_scaled (uM := (⟨u, huM⟩ : M)) (vM := (⟨v, hvM⟩ : M)) hR hu hv hZu hZv hnot

/-- **Strict ultrametric, additive form.** If `v x < v y` then
    `v (x + y) = v y`. -/
theorem BSD_val_add_eq_of_lt {F : Type*} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ)))
    {x y : F} (h : v x < v y) : v (x + y) = v y := by
  apply le_antisymm
  · have hle : v (x + y) ≤ max (v x) (v y) := v.map_add_le_max' x y
    rwa [max_eq_right h.le] at hle
  · have h2 : v y ≤ max (v (x + y)) (v x) := by
      have h4 : v ((x + y) + -x) ≤ max (v (x + y)) (v (-x)) :=
        v.map_add_le_max' (x + y) (-x)
      have e1 : (x + y) + -x = y := by ring
      rwa [e1, v.map_neg x] at h4
    rcases max_choice (v (x + y)) (v x) with hm | hm
    · rwa [hm] at h2
    · rw [hm] at h2
      exact absurd h2 (not_le.mpr h)

/-- **Strict ultrametric, subtractive form.** If `v x < v y` then
    `v (x - y) = v y`. -/
theorem BSD_val_sub_eq_of_lt {F : Type*} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ)))
    {x y : F} (h : v x < v y) : v (x - y) = v y := by
  have h1 := BSD_val_add_eq_of_lt v (x := x) (y := -y) (by rwa [v.map_neg y])
  rw [← sub_eq_add_neg, v.map_neg y] at h1
  exact h1

/-- **Strict ultrametric, subtractive form (mirrored).** If `v y < v x`
    then `v (x - y) = v x`. -/
theorem BSD_val_sub_eq_of_gt {F : Type*} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ)))
    {x y : F} (h : v y < v x) : v (x - y) = v x := by
  have h1 : v (y - x) = v x := BSD_val_sub_eq_of_lt v h
  have h2 : v (-(y - x)) = v (y - x) := v.map_neg _
  rw [neg_sub] at h2
  exact h2.trans h1

/-- **Inertia preserves ideal powers.** For `τ` in the inertia group at
    `𝔓0`, `τ • (𝔓0 ^ n) = 𝔓0 ^ n` for every `n`. -/
theorem BSD_smul_pow_inertia {M : IntermediateField BSD_K43 BSD_Kbar43}
    [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    {𝔓0 : Ideal (NumberField.RingOfIntegers M)}
    {τ : M ≃ₐ[BSD_K43] M} (hτ : τ ∈ Ideal.inertia Gal(M/BSD_K43) 𝔓0)
    (n : ℕ) : τ • (𝔓0 ^ n) = 𝔓0 ^ n := by
  have hstab : τ • 𝔓0 = 𝔓0 :=
    MulAction.mem_stabilizer_iff.mp (Ideal.inertia_le_stabilizer 𝔓0 hτ)
  have hsmul_ring : ∀ (σ : M ≃ₐ[BSD_K43] M) (x y : NumberField.RingOfIntegers M),
      σ • (x * y) = (σ • x) * (σ • y) := by
    intro σ x y
    apply Subtype.ext
    show ((σ • (x * y) : NumberField.RingOfIntegers M) : M) =
      (((σ • x) * (σ • y) : NumberField.RingOfIntegers M) : M)
    simp only [map_mul, BSD_gal_smul_coe]
  have hsmul_le : ∀ (σ : M ≃ₐ[BSD_K43] M) (I J : Ideal (NumberField.RingOfIntegers M)),
      σ • (I * J) ≤ (σ • I) * (σ • J) := by
    intro σ I J
    rw [← Ideal.pointwise_smul_le_pointwise_smul_iff (a := σ⁻¹), inv_smul_smul]
    rw [Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_inv_pointwise_smul_iff, hsmul_ring]
    exact Ideal.mul_mem_mul
      (Ideal.smul_mem_pointwise_smul σ x I hx)
      (Ideal.smul_mem_pointwise_smul σ y J hy)
  have hsmul_mul : ∀ (σ : M ≃ₐ[BSD_K43] M) (I J : Ideal (NumberField.RingOfIntegers M)),
      σ • (I * J) = (σ • I) * (σ • J) := by
    intro σ I J
    apply le_antisymm (hsmul_le σ I J)
    rw [Ideal.subset_pointwise_smul_iff]
    have h := hsmul_le σ⁻¹ (σ • I) (σ • J)
    rwa [inv_smul_smul, inv_smul_smul] at h
  induction n with
  | zero =>
    simp only [pow_zero]
    ext x
    simp [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  | succ n ih =>
    have h2 : 𝔓0 ^ (n + 1) = 𝔓0 ^ n * 𝔓0 := pow_succ _ _
    rw [h2, hsmul_mul, ih, hstab]

/-- **Inertia does not increase the `𝔓0`-adic valuation.** For `τ` in the
    inertia group at `𝔓0` and `a : 𝓞 M`,
    `intValuation (τ • a) ≤ intValuation a`. -/
theorem BSD_intValuation_smul_le {M : IntermediateField BSD_K43 BSD_Kbar43}
    [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    {𝔓0 : Ideal (NumberField.RingOfIntegers M)} (h𝔓0 : 𝔓0.IsPrime) (h𝔓0ne : 𝔓0 ≠ ⊥)
    {τ : M ≃ₐ[BSD_K43] M} (hτ : τ ∈ Ideal.inertia Gal(M/BSD_K43) 𝔓0)
    (a : NumberField.RingOfIntegers M) :
    (⟨𝔓0, h𝔓0, h𝔓0ne⟩ :
      IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers M)).intValuation
        (τ • a)
      ≤ (⟨𝔓0, h𝔓0, h𝔓0ne⟩ :
        IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers M)).intValuation
          a := by
  set v := (⟨𝔓0, h𝔓0, h𝔓0ne⟩ :
    IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers M)) with hv
  by_cases ha : a = 0
  · simp [ha]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, v.intValuation a = WithZero.exp (-(k : ℤ)) :=
      ⟨(Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors,
        v.intValuation_if_neg ha⟩
    rw [hk, IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem]
    show τ • a ∈ 𝔓0 ^ k
    have ha_mem : a ∈ 𝔓0 ^ k := by
      have h1 : v.intValuation a ≤ WithZero.exp (-(k : ℤ)) := le_of_eq hk
      rw [IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem] at h1
      exact h1
    rw [← BSD_smul_pow_inertia hτ k]
    exact Ideal.smul_mem_pointwise_smul τ a _ ha_mem

/-- **Inertia preserves the `𝔓0`-adic valuation on `𝓞 M`.** -/
theorem BSD_intValuation_smul_invariant {M : IntermediateField BSD_K43 BSD_Kbar43}
    [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    {𝔓0 : Ideal (NumberField.RingOfIntegers M)} (h𝔓0 : 𝔓0.IsPrime) (h𝔓0ne : 𝔓0 ≠ ⊥)
    {τ : M ≃ₐ[BSD_K43] M} (hτ : τ ∈ Ideal.inertia Gal(M/BSD_K43) 𝔓0)
    (a : NumberField.RingOfIntegers M) :
    (⟨𝔓0, h𝔓0, h𝔓0ne⟩ :
      IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers M)).intValuation
        (τ • a)
      = (⟨𝔓0, h𝔓0, h𝔓0ne⟩ :
        IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers M)).intValuation
          a := by
  apply le_antisymm (BSD_intValuation_smul_le h𝔓0 h𝔓0ne hτ a)
  have h := BSD_intValuation_smul_le h𝔓0 h𝔓0ne (inv_mem hτ) (τ • a)
  rwa [inv_smul_smul] at h

/-- **Inertia preserves the `𝔓0`-adic valuation on `M`.** -/
theorem BSD_valuation_smul_invariant {M : IntermediateField BSD_K43 BSD_Kbar43}
    [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    {𝔓0 : Ideal (NumberField.RingOfIntegers M)} (h𝔓0 : 𝔓0.IsPrime) (h𝔓0ne : 𝔓0 ≠ ⊥)
    {τ : M ≃ₐ[BSD_K43] M} (hτ : τ ∈ Ideal.inertia Gal(M/BSD_K43) 𝔓0)
    (x : M) :
    (⟨𝔓0, h𝔓0, h𝔓0ne⟩ :
      IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers M)).valuation M
        (τ x)
      = (⟨𝔓0, h𝔓0, h𝔓0ne⟩ :
        IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers M)).valuation M
          x := by
  set v := (⟨𝔓0, h𝔓0, h𝔓0ne⟩ :
    IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers M)) with hv
  have hvcoe : ∀ y : NumberField.RingOfIntegers M,
      v.valuation M (y : M) = v.intValuation y :=
    fun y => IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (v := v) (K := M) y
  obtain ⟨⟨a, b⟩, hx⟩ :=
    IsLocalization.surj (nonZeroDivisors (NumberField.RingOfIntegers M)) x
  have hb0 : b.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have hx' : x * (b.1 : M) = (a : M) := hx
  have hτx : τ x * ((τ • b.1 : NumberField.RingOfIntegers M) : M)
      = ((τ • a : NumberField.RingOfIntegers M) : M) := by
    have h1 : τ (x * (b.1 : M)) = τ (a : M) := by rw [hx']
    rw [map_mul] at h1
    rwa [BSD_gal_smul_coe, BSD_gal_smul_coe]
  have e1 : v.valuation M (τ x) * v.intValuation b.1 = v.intValuation a := by
    have h := congrArg (v.valuation M) hτx
    rw [map_mul] at h
    simp only [hvcoe] at h
    rw [hv] at h
    simp only [BSD_intValuation_smul_invariant h𝔓0 h𝔓0ne hτ] at h
    exact h
  have e2 : v.valuation M x * v.intValuation b.1 = v.intValuation a := by
    have h : v.valuation M (x * (b.1 : M)) = v.valuation M (a : M) := by rw [hx']
    rw [map_mul] at h
    simp only [hvcoe] at h
    exact h
  have hc : v.intValuation b.1 ≠ 0 := v.intValuation_ne_zero b.1 hb0
  exact mul_right_cancel₀ hc (e1.trans e2.symm)

/-- **Points are determined by their coordinates.** Two points of
    `E (K̄)` with the same `x`- and `y`-coordinates are equal. -/
theorem BSD_point_eq_of_coords {A B : BSD_E143Points BSD_Kbar43}
    (hx : BSD_xCoord A = BSD_xCoord B) (hy : BSD_yCoord A = BSD_yCoord B) :
    A = B := by
  cases A with
  | zero =>
    cases B with
    | zero => rfl
    | some x y h =>
      have hx0 : x = 0 := hx.symm
      have hy0 : y = 0 := hy.symm
      subst hx0; subst hy0
      exfalso
      have h1 := h.1
      simp [WeierstrassCurve.Affine.Equation, BSD_E143] at h1
  | some x y h =>
    cases B with
    | zero =>
      have hx0 : x = 0 := hx
      have hy0 : y = 0 := hy
      subst hx0; subst hy0
      exfalso
      have h1 := h.1
      simp [WeierstrassCurve.Affine.Equation, BSD_E143] at h1
    | some x' y' h' =>
      have hx0 : x = x' := hx
      have hy0 : y = y' := hy
      subst hx0; subst hy0
      rfl

open Classical in
/-- **The Möbius identities for translation by a nonzero `2`-torsion
    point.** For `Q` arbitrary and `T ≠ 0` with `2 • T = 0` and
    `x_Q ≠ x_T`, in the scaled coordinates `u = 2x`, `v = 2y` (so
    `v_T = -1` and `ψ(u_T) = 0` for `ψ(W) = W³ - 2W² - 4W - 14`):
    `(u_{Q+T} - u_T)(u_Q - u_T) = ψ'(u_T)` and
    `(v_{Q+T} + 1)(u_Q - u_T)² = -(v_Q + 1) ψ'(u_T)`. -/
theorem BSD_mobius_identities {Q T : BSD_E143Points BSD_Kbar43}
    (hQ0 : Q ≠ 0) (hT : 2 • T = 0) (hT0 : T ≠ 0)
    (hx : BSD_xCoord Q ≠ BSD_xCoord T) :
    (2 * BSD_xCoord (Q + T) - 2 * BSD_xCoord T) * (2 * BSD_xCoord Q - 2 * BSD_xCoord T)
      = 3 * (2 * BSD_xCoord T) ^ 2 - 4 * (2 * BSD_xCoord T) - 4 ∧
    (2 * BSD_yCoord (Q + T) + 1) * (2 * BSD_xCoord Q - 2 * BSD_xCoord T) ^ 2
      = -(2 * BSD_yCoord Q + 1)
        * (3 * (2 * BSD_xCoord T) ^ 2 - 4 * (2 * BSD_xCoord T) - 4) := by
  classical
  cases Q with
  | zero => exact absurd rfl hQ0
  | some xQ yQ hQ' =>
    cases T with
    | zero => exact absurd rfl hT0
    | some xT yT hT' =>
      have ha2 : BSD_Ebar.a₂ = -1 := by simp [BSD_Ebar, BSD_E143]
      have ha4 : BSD_Ebar.a₄ = -1 := by simp [BSD_Ebar, BSD_E143]
      have ha6 : BSD_Ebar.a₆ = -2 := by simp [BSD_Ebar, BSD_E143]
      have hx' : xQ ≠ xT := hx
      have hUt : (2 : BSD_Kbar43) * xQ - 2 * xT ≠ 0 := by
        have h2 : (2 : BSD_Kbar43) ≠ 0 := two_ne_zero
        have hrw : (2 : BSD_Kbar43) * xQ - 2 * xT = 2 * (xQ - xT) := by ring
        rw [hrw]
        exact mul_ne_zero h2 (sub_ne_zero.mpr hx')
      set TE2 : BSD_E2 := ⟨WeierstrassCurve.Affine.Point.some xT yT hT',
        BSD_mem_E2.mpr hT⟩ with hTE2def
      have h2yT : 2 * yT = -1 := BSD_two_mul_yCoord_of_ne (P := TE2) hT0
      have hyT : yT = -1 / 2 := by linear_combination h2yT / 2
      have hroot : BSD_scaledPolyInt.IsRoot (BSD_intCoord TE2).1 :=
        BSD_intCoord_isRoot (P := TE2) hT0
      have hev : BSD_scaledPolyInt.eval (BSD_intCoord TE2).1 = 0 := hroot
      rw [BSD_scaledPolyInt_eval] at hev
      have hfst : algebraMap BSD_IntClosureK BSD_Kbar43 (BSD_intCoord TE2).1
          = 2 * xT := BSD_intCoord_fst_val TE2
      have hψT : (2 * xT) ^ 3 - 2 * (2 * xT) ^ 2 - 4 * (2 * xT) - 14 = 0 := by
        have h2 := congrArg (algebraMap BSD_IntClosureK BSD_Kbar43) hev
        simp only [map_sub, map_pow, map_mul, map_ofNat, map_zero] at h2
        rw [hfst] at h2
        exact h2
      have hEq : yQ ^ 2 + yQ = xQ ^ 3 - xQ ^ 2 - xQ - 2 := by
        have h1 := hQ'.1
        rw [WeierstrassCurve.Affine.equation_iff] at h1
        rw [BSD_Ebar_a1, BSD_Ebar_a3, ha2, ha4, ha6] at h1
        linear_combination h1
      have hEQ : 2 * (2 * yQ + 1) ^ 2
          = (2 * xQ) ^ 3 - 2 * (2 * xQ) ^ 2 - 4 * (2 * xQ) - 14 := by
        linear_combination 8 * hEq
      have hsum : WeierstrassCurve.Affine.Point.some xQ yQ hQ'
            + WeierstrassCurve.Affine.Point.some xT yT hT'
          = WeierstrassCurve.Affine.Point.some
              (BSD_Ebar.addX xQ xT (BSD_Ebar.slope xQ xT yQ yT))
              (BSD_Ebar.addY xQ xT yQ (BSD_Ebar.slope xQ xT yQ yT))
              (WeierstrassCurve.Affine.nonsingular_add hQ' hT'
                (fun hxy => hx' hxy.left)) :=
        WeierstrassCurve.Affine.Point.add_of_X_ne hx'
      have hAform : (2 * BSD_Ebar.addX xQ xT (BSD_Ebar.slope xQ xT yQ yT) - 2 * xT)
            * (2 * xQ - 2 * xT)
          = 3 * (2 * xT) ^ 2 - 4 * (2 * xT) - 4 := by
        rw [WeierstrassCurve.Affine.addX_of_X_ne hx', BSD_Ebar_a1, ha2, hyT]
        field_simp [hUt, sub_ne_zero.mpr hx']
        linear_combination hEQ / 2 + hψT / 2
      have hYf : 2 * BSD_Ebar.addY xQ xT yQ (BSD_Ebar.slope xQ xT yQ yT) + 1
          = 2 * ((yQ - yT) / (xQ - xT))
              * (xQ - BSD_Ebar.addX xQ xT (BSD_Ebar.slope xQ xT yQ yT))
            - (2 * yQ + 1) := by
        simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
          WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.slope_of_X_ne hx',
          BSD_Ebar_a1, BSD_Ebar_a3]
        ring
      have hBform : (2 * BSD_Ebar.addY xQ xT yQ (BSD_Ebar.slope xQ xT yQ yT) + 1)
            * (2 * xQ - 2 * xT) ^ 2
          = -(2 * yQ + 1) * (3 * (2 * xT) ^ 2 - 4 * (2 * xT) - 4) := by
        have hℓ : (yQ - yT) / (xQ - xT) = (2 * yQ + 1) / (2 * xQ - 2 * xT) := by
          rw [hyT]
          field_simp [hUt, sub_ne_zero.mpr hx']
          ring
        have hstep : (2 * ((2 * yQ + 1) / (2 * xQ - 2 * xT))
              * (xQ - BSD_Ebar.addX xQ xT (BSD_Ebar.slope xQ xT yQ yT)) - (2 * yQ + 1))
            * (2 * xQ - 2 * xT) ^ 2
          = -(2 * yQ + 1) * ((2 * BSD_Ebar.addX xQ xT (BSD_Ebar.slope xQ xT yQ yT)
              - 2 * xT) * (2 * xQ - 2 * xT)) := by
          field_simp [hUt]
          ring
        rw [hYf, hℓ]
        rw [hAform] at hstep
        exact hstep
      constructor
      · rw [hsum]
        show (2 * BSD_Ebar.addX xQ xT (BSD_Ebar.slope xQ xT yQ yT) - 2 * xT)
            * (2 * xQ - 2 * xT) = 3 * (2 * xT) ^ 2 - 4 * (2 * xT) - 4
        exact hAform
      · rw [hsum]
        show (2 * BSD_Ebar.addY xQ xT yQ (BSD_Ebar.slope xQ xT yQ yT) + 1)
            * (2 * xQ - 2 * xT) ^ 2
          = -(2 * yQ + 1) * (3 * (2 * xT) ^ 2 - 4 * (2 * xT) - 4)
        exact hBform

open Classical in
/-- The `𝔓t = ⊥` case of deliverable 3: an inertia element at the
    zero prime of `BSD_IntClosureK` acts trivially on the ring of
    integers of every finite Galois level, hence fixes the scaled
    coordinates of `Q`, hence fixes `Q`. -/
theorem BSD_inertia_bot_fixes {P Q : BSD_E143Points BSD_Kbar43} (hQ : 2 • Q = P)
    {σ : BSD_GK} (hσ : σ ∈ (⊥ : Ideal BSD_IntClosureK).inertia BSD_GK)
    (hσP : BSD_galoisAction σ P = P) : BSD_galoisAction σ Q = Q := by
  classical
  set M : IntermediateField BSD_K43 BSD_Kbar43 :=
    IntermediateField.normalClosure BSD_K43
      (IntermediateField.adjoin BSD_K43
        ({2 * BSD_xCoord Q, 2 * BSD_yCoord Q} : Set BSD_Kbar43)) BSD_Kbar43 with hMdef
  have huM : 2 * BSD_xCoord Q ∈ M :=
    IntermediateField.le_normalClosure _
      (IntermediateField.subset_adjoin _ _ (by simp))
  have hvM : 2 * BSD_yCoord Q ∈ M :=
    IntermediateField.le_normalClosure _
      (IntermediateField.subset_adjoin _ _ (by simp))
  set uM : M := ⟨2 * BSD_xCoord Q, huM⟩ with huMdef
  set vM : M := ⟨2 * BSD_yCoord Q, hvM⟩ with hvMdef
  haveI : FiniteDimensional BSD_K43 M := inferInstance
  haveI : IsGalois BSD_K43 M := inferInstance
  have hcontract : BSD_contractedPrimeM M ⊥ = ⊥ :=
    Ideal.comap_bot_of_injective (BSD_intClosureEmbed M) (BSD_intClosureEmbed_injective M)
  have hτ : BSD_restrictHom M σ ∈ Ideal.inertia Gal(M/BSD_K43)
      (⊥ : Ideal (NumberField.RingOfIntegers M)) := by
    have h := BSD_map_inertia_le (M := M) (⊥ : Ideal BSD_IntClosureK)
    rw [hcontract] at h
    exact h (Subgroup.mem_map.mpr ⟨σ, hσ, rfl⟩)
  have hτfix : ∀ x : NumberField.RingOfIntegers M,
      BSD_restrictHom M σ • x = x := by
    intro x
    have h := Ideal.mem_inertia.mp hτ x
    rw [Ideal.mem_bot] at h
    exact sub_eq_zero.mp h
  have hτcoord : ∀ (w : M) (x : NumberField.RingOfIntegers M),
      ((x : M)) = w → BSD_restrictHom M σ w = w := by
    intro w x hxw
    have h := hτfix x
    have h2 : ((BSD_restrictHom M σ • x : NumberField.RingOfIntegers M) : M)
        = ((x : NumberField.RingOfIntegers M) : M) :=
      congrArg (fun y : NumberField.RingOfIntegers M => (y : M)) h
    rw [BSD_gal_smul_coe] at h2
    rwa [hxw] at h2
  obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj
    (nonZeroDivisors (NumberField.RingOfIntegers M)) uM
  have hd0 : ((d.1 : NumberField.RingOfIntegers M) : M) ≠ 0 := by
    have h1 : d.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.2
    intro hcon
    apply h1
    exact Subtype.ext hcon
  have hτd : BSD_restrictHom M σ ((d.1 : NumberField.RingOfIntegers M) : M)
      = ((d.1 : NumberField.RingOfIntegers M) : M) :=
    hτcoord _ d.1 rfl
  have hτn : BSD_restrictHom M σ ((n : NumberField.RingOfIntegers M) : M)
      = ((n : NumberField.RingOfIntegers M) : M) :=
    hτcoord _ n rfl
  have hτu : BSD_restrictHom M σ uM = uM := by
    have step1 : BSD_restrictHom M σ uM
        * ((d.1 : NumberField.RingOfIntegers M) : M)
        = ((n : NumberField.RingOfIntegers M) : M) := by
      rw [← hτd, ← map_mul, hnd]
      exact hτn
    exact mul_right_cancel₀ hd0 (by rw [step1, hnd])
  obtain ⟨⟨n₂, d₂⟩, hnd₂⟩ := IsLocalization.surj
    (nonZeroDivisors (NumberField.RingOfIntegers M)) vM
  have hd20 : ((d₂.1 : NumberField.RingOfIntegers M) : M) ≠ 0 := by
    have h1 : d₂.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d₂.2
    intro hcon
    apply h1
    exact Subtype.ext hcon
  have hτd₂ : BSD_restrictHom M σ ((d₂.1 : NumberField.RingOfIntegers M) : M)
      = ((d₂.1 : NumberField.RingOfIntegers M) : M) :=
    hτcoord _ d₂.1 rfl
  have hτn₂ : BSD_restrictHom M σ ((n₂ : NumberField.RingOfIntegers M) : M)
      = ((n₂ : NumberField.RingOfIntegers M) : M) :=
    hτcoord _ n₂ rfl
  have hτv : BSD_restrictHom M σ vM = vM := by
    have step1 : BSD_restrictHom M σ vM
        * ((d₂.1 : NumberField.RingOfIntegers M) : M)
        = ((n₂ : NumberField.RingOfIntegers M) : M) := by
      rw [← hτd₂, ← map_mul, hnd₂]
      exact hτn₂
    exact mul_right_cancel₀ hd20 (by rw [step1, hnd₂])
  have hxcoord : BSD_xCoord (BSD_galoisAction σ Q) = BSD_xCoord Q := by
    have h3 : algebraMap M BSD_Kbar43 uM = 2 * BSD_xCoord Q := rfl
    have h2 : σ (algebraMap M BSD_Kbar43 uM) = algebraMap M BSD_Kbar43 uM := by
      rw [IntermediateField.algebraMap_apply, ← BSD_restrictHom_apply_coe, hτu]
    have h1 : σ (2 * BSD_xCoord Q) = 2 * BSD_xCoord Q := by rwa [h3] at h2
    have h4 : (2 : BSD_Kbar43) * BSD_xCoord (BSD_galoisAction σ Q)
        = σ (2 * BSD_xCoord Q) := by
      rw [BSD_xCoord_galois, map_mul]
      congr 1
      exact (map_ofNat _ _).symm
    have h5 : (2 : BSD_Kbar43) * BSD_xCoord (BSD_galoisAction σ Q)
        = 2 * BSD_xCoord Q := by rw [h4, h1]
    exact mul_left_cancel₀ (two_ne_zero) h5
  have hycoord : BSD_yCoord (BSD_galoisAction σ Q) = BSD_yCoord Q := by
    have h3 : algebraMap M BSD_Kbar43 vM = 2 * BSD_yCoord Q := rfl
    have h2 : σ (algebraMap M BSD_Kbar43 vM) = algebraMap M BSD_Kbar43 vM := by
      rw [IntermediateField.algebraMap_apply, ← BSD_restrictHom_apply_coe, hτv]
    have h1 : σ (2 * BSD_yCoord Q) = 2 * BSD_yCoord Q := by rwa [h3] at h2
    have h4 : (2 : BSD_Kbar43) * BSD_yCoord (BSD_galoisAction σ Q)
        = σ (2 * BSD_yCoord Q) := by
      calc (2 : BSD_Kbar43) * BSD_yCoord (BSD_galoisAction σ Q)
          = (2 : BSD_Kbar43) * σ (BSD_yCoord Q) := by rw [BSD_yCoord_galois]
        _ = σ (2 : BSD_Kbar43) * σ (BSD_yCoord Q) := by
          congr 1
          exact (map_ofNat σ 2).symm
        _ = σ (2 * BSD_yCoord Q) := (map_mul σ _ _).symm
    have h5 : (2 : BSD_Kbar43) * BSD_yCoord (BSD_galoisAction σ Q)
        = 2 * BSD_yCoord Q := by rw [h4, h1]
    exact mul_left_cancel₀ (two_ne_zero) h5
  have hQQ : BSD_galoisAction σ Q = Q := BSD_point_eq_of_coords hxcoord hycoord
  exact hQQ

set_option maxHeartbeats 1600000 in
open Classical in
/-- The `𝔓t ≠ ⊥` case of deliverable 3, as a standalone lemma:
    with `T = σQ - Q` a nonzero `2`-torsion point whose
    `x`-coordinate differs from `Q`'s, the projective reduction at
    a finite Galois level forces a contradiction in the residue
    field. -/
theorem BSD_inertia_fixes_halving_main {𝔓t : Ideal BSD_IntClosureK} (h𝔓t : 𝔓t.IsPrime)
    (h𝔭 : (BSD_contractedPrimeK43 𝔓t).IsPrime)
    (hS : BSD_contractedPrimeK43 𝔓t ∉ BSD_S43)
    {Q : BSD_E143Points BSD_Kbar43}
    {σ : BSD_GK} (hσ : σ ∈ 𝔓t.inertia BSD_GK) (h𝔓tbot : 𝔓t ≠ ⊥)
    {T : BSD_E143Points BSD_Kbar43} (hTdef : T = BSD_galoisAction σ Q - Q)
    (h2T : 2 • T = 0) (hσQ : BSD_galoisAction σ Q = Q + T) (hT0 : T ≠ 0)
    (hx : BSD_xCoord Q ≠ BSD_xCoord T) : False := by
  classical
  have ha2 : BSD_Ebar.a₂ = -1 := by simp [BSD_Ebar, BSD_E143]
  have ha4 : BSD_Ebar.a₄ = -1 := by simp [BSD_Ebar, BSD_E143]
  have ha6 : BSD_Ebar.a₆ = -2 := by simp [BSD_Ebar, BSD_E143]
  have hS' : ∀ p ∈ ({2, 11, 13} : Finset ℕ),
      BSD_contractedPrimeK43 𝔓t ∉ Ideal.primesOver (Ideal.span {((p : ℤ))})
        (NumberField.RingOfIntegers BSD_K43) :=
    fun p hp hmem => hS (BSD_mem_S43_iff.mpr ⟨p, hp, hmem⟩)
  have hQ0 : Q ≠ 0 := by
    intro h
    apply hT0
    rw [hTdef, h]
    simp [map_zero]
  have hMob := BSD_mobius_identities hQ0 h2T hT0 hx
  obtain ⟨z, hz𝔓t, hz0⟩ : ∃ z ∈ 𝔓t, z ≠ 0 :=
    (Submodule.ne_bot_iff 𝔓t).mp h𝔓tbot
  set M : IntermediateField BSD_K43 BSD_Kbar43 :=
    IntermediateField.normalClosure BSD_K43
      (IntermediateField.adjoin BSD_K43
        ({2 * BSD_xCoord Q, 2 * BSD_yCoord Q, 2 * BSD_xCoord T,
          (z : BSD_Kbar43)} : Set BSD_Kbar43)) BSD_Kbar43 with hMdef
  have huM : 2 * BSD_xCoord Q ∈ M :=
    IntermediateField.le_normalClosure _
      (IntermediateField.subset_adjoin _ _ (by simp))
  have hvM : 2 * BSD_yCoord Q ∈ M :=
    IntermediateField.le_normalClosure _
      (IntermediateField.subset_adjoin _ _ (by simp))
  have htM : 2 * BSD_xCoord T ∈ M :=
    IntermediateField.le_normalClosure _
      (IntermediateField.subset_adjoin _ _ (by simp))
  have hzM : (z : BSD_Kbar43) ∈ M :=
    IntermediateField.le_normalClosure _
      (IntermediateField.subset_adjoin _ _ (by simp))
  set uM : M := ⟨2 * BSD_xCoord Q, huM⟩ with huMdef
  set vM : M := ⟨2 * BSD_yCoord Q, hvM⟩ with hvMdef
  set tM : M := ⟨2 * BSD_xCoord T, htM⟩ with htMdef
  set zM : M := ⟨(z : BSD_Kbar43), hzM⟩ with hzMdef
  haveI : FiniteDimensional BSD_K43 M := inferInstance
  haveI : IsGalois BSD_K43 M := inferInstance
  set τ : Gal(M/BSD_K43) := BSD_restrictHom M σ with hτdef
  set 𝔓0 : Ideal (NumberField.RingOfIntegers M) := BSD_contractedPrimeM M 𝔓t with h𝔓0def
  have h𝔓0prime : 𝔓0.IsPrime := inferInstance
  have hτ : τ ∈ Ideal.inertia Gal(M/BSD_K43) 𝔓0 := by
    have h := BSD_map_inertia_le (M := M) 𝔓t
    exact h (Subgroup.mem_map.mpr ⟨σ, hσ, rfl⟩)
  have hzint : IsIntegral ℤ (z : BSD_Kbar43) := z.2
  have hzM_int : IsIntegral ℤ zM :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := M) (B := BSD_Kbar43)).mp (by
      rw [IntermediateField.algebraMap_apply]
      exact hzint)
  set zInt : NumberField.RingOfIntegers M := ⟨zM, hzM_int⟩ with hzIntdef
  have hzInt_mem : zInt ∈ 𝔓0 := by
    have hzeq : BSD_intClosureEmbed M zInt = z := by
      apply Subtype.ext
      show algebraMap M BSD_Kbar43 (zInt : M) = (z : BSD_Kbar43)
      rw [IntermediateField.algebraMap_apply]
      rfl
    show zInt ∈ 𝔓t.comap (BSD_intClosureEmbed M)
    rw [Ideal.mem_comap, hzeq]
    exact hz𝔓t
  have h𝔓0ne : 𝔓0 ≠ ⊥ := by
    intro hbot
    have h1 : zInt ∈ (⊥ : Ideal (NumberField.RingOfIntegers M)) := hbot ▸ hzInt_mem
    have h2 : zInt = 0 := Ideal.mem_bot.mp h1
    have h3 : (z : BSD_Kbar43) = 0 := by
      have h4 : (zInt : M) = 0 := by
        have h5 := congrArg (fun w : NumberField.RingOfIntegers M => (w : M)) h2
        exact h5
      have h6 : ((zInt : M) : BSD_Kbar43) = 0 := by
        have h5 : ((zInt : M) : BSD_Kbar43) = ((0 : M) : BSD_Kbar43) := by rw [h4]
        exact h5
      exact h6
    exact hz0 (Subtype.ext h3)
  have htint : IsIntegral ℤ tM :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := M) (B := BSD_Kbar43)).mp (by
      rw [IntermediateField.algebraMap_apply]
      exact BSD_isIntegral_two_mul_xCoord ⟨T, BSD_mem_E2.mpr h2T⟩)
  set tI : NumberField.RingOfIntegers M := ⟨tM, htint⟩ with htIdef
  have hψIint : IsIntegral ℤ (3 * tM ^ 2 - 4 * tM - 4) := by
    have h3M : IsIntegral ℤ (3 : M) := by
      have h : (3 : M) = algebraMap ℤ M 3 := (map_ofNat (algebraMap ℤ M) 3).symm
      rw [h]; exact isIntegral_algebraMap
    have h4M : IsIntegral ℤ (4 : M) := by
      have h : (4 : M) = algebraMap ℤ M 4 := (map_ofNat (algebraMap ℤ M) 4).symm
      rw [h]; exact isIntegral_algebraMap
    exact ((h3M.mul (htint.pow 2)).sub (h4M.mul htint)).sub h4M
  set ψI : NumberField.RingOfIntegers M := ⟨3 * tM ^ 2 - 4 * tM - 4, hψIint⟩ with hψIdef
  set b : BSD_IntClosureK := (BSD_intCoord ⟨T, BSD_mem_E2.mpr h2T⟩).1 with hbdef
  set ψ'val : BSD_IntClosureK := 3 * b ^ 2 - 4 * b - 4 with hψ'valdef
  have hψTK : (2 * BSD_xCoord T) ^ 3 - 2 * (2 * BSD_xCoord T) ^ 2
      - 4 * (2 * BSD_xCoord T) - 14 = 0 := by
    have hbroot : BSD_scaledPolyInt.IsRoot b :=
      BSD_intCoord_isRoot (P := ⟨T, BSD_mem_E2.mpr h2T⟩) hT0
    have hev : BSD_scaledPolyInt.eval b = 0 := hbroot
    rw [BSD_scaledPolyInt_eval] at hev
    have h2 := congrArg (algebraMap BSD_IntClosureK BSD_Kbar43) hev
    simp only [map_sub, map_pow, map_mul, map_ofNat, map_zero] at h2
    rw [show algebraMap BSD_IntClosureK BSD_Kbar43 b = 2 * BSD_xCoord T from
      BSD_intCoord_fst_val _] at h2
    exact h2
  have hψ'val_notmem : ψ'val ∉ 𝔓t := by
    intro hmem
    have hbroot : BSD_scaledPolyInt.IsRoot b :=
      BSD_intCoord_isRoot (P := ⟨T, BSD_mem_E2.mpr h2T⟩) hT0
    have hdeval : (Polynomial.derivative BSD_scaledPolyInt).eval b
        = 3 * b ^ 2 - 4 * b - 4 := by
      have hd : Polynomial.derivative BSD_scaledPolyInt
          = ((Polynomial.C 3 * Polynomial.X ^ 2 - Polynomial.C 4 * Polynomial.X
              - Polynomial.C 4 : Polynomial ℤ).map
              (algebraMap ℤ BSD_IntClosureK)) := by
        show Polynomial.derivative (BSD_twoTorsionScaledPoly.map
          (algebraMap ℤ BSD_IntClosureK)) = _
        rw [Polynomial.derivative_map, BSD_derivative_scaledPoly]
      rw [hd, Polynomial.eval_map]
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_X]
      simp only [map_ofNat]
    have hev := congrArg (fun p : Polynomial BSD_IntClosureK => p.eval b)
      BSD_bezoutInt
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hev
    rw [show BSD_scaledPolyInt.eval b = 0 from hbroot, hdeval] at hev
    have h3718 : (3718 : BSD_IntClosureK) ∈ 𝔓t := by
      rw [← hev]
      exact 𝔓t.add_mem (by rw [mul_zero]; exact Ideal.zero_mem _)
        (BSD_mul_mem_of_mem_right _ hmem)
    exact BSD_3718_not_mem h𝔭 hS' h3718
  have hψembed : BSD_intClosureEmbed M ψI = ψ'val := by
    apply Subtype.ext
    show algebraMap M BSD_Kbar43 (ψI : M) = (ψ'val : BSD_Kbar43)
    rw [IntermediateField.algebraMap_apply]
    show 3 * (2 * BSD_xCoord T) ^ 2 - 4 * (2 * BSD_xCoord T) - 4
        = 3 * ((BSD_intCoord ⟨T, BSD_mem_E2.mpr h2T⟩).1 : BSD_Kbar43) ^ 2
          - 4 * ((BSD_intCoord ⟨T, BSD_mem_E2.mpr h2T⟩).1 : BSD_Kbar43) - 4
    rw [show ((BSD_intCoord ⟨T, BSD_mem_E2.mpr h2T⟩).1 : BSD_Kbar43)
        = 2 * BSD_xCoord T from BSD_intCoord_fst_val _]
  have hψInot : ψI ∉ 𝔓0 := by
    intro hmem
    apply hψ'val_notmem
    rw [← hψembed]
    exact Ideal.mem_comap.mp hmem
  set v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers M) :=
    ⟨𝔓0, h𝔓0prime, h𝔓0ne⟩ with hvdef
  have hvcoe : ∀ y : NumberField.RingOfIntegers M,
      v.valuation M (y : M) = v.intValuation y :=
    fun y => IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap
      (v := v) (K := M) y
  have hvψ : v.intValuation ψI = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl]
    exact hψInot
  have hvψM : v.valuation M (3 * tM ^ 2 - 4 * tM - 4) = 1 := by
    have h := hvcoe ψI
    rw [hvψ] at h
    exact h
  have hvt : v.valuation M tM ≤ 1 := by
    have htIeq : v.valuation M tM = v.intValuation tI := hvcoe tI
    rw [htIeq]
    exact v.intValuation_le_one tI
  have hv2 : v.intValuation (2 : NumberField.RingOfIntegers M) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl]
    intro hmem
    apply BSD_3718_not_mem h𝔭 hS'
    have h2mem : (2 : BSD_IntClosureK) ∈ 𝔓t := by
      have h : BSD_intClosureEmbed M (2 : NumberField.RingOfIntegers M) ∈ 𝔓t :=
        Ideal.mem_comap.mp
          (show (2 : NumberField.RingOfIntegers M) ∈ BSD_contractedPrimeM M 𝔓t
            from hmem)
      have h2 : BSD_intClosureEmbed M (2 : NumberField.RingOfIntegers M)
          = (2 : BSD_IntClosureK) := map_ofNat _ _
      rwa [h2] at h
    have h3718eq : (3718 : BSD_IntClosureK) = 1859 * 2 := by norm_num
    rw [h3718eq]
    exact BSD_mul_mem_of_mem_right _ h2mem
  have hv2M : v.valuation M (2 : M) = 1 := by
    have h := hvcoe (2 : NumberField.RingOfIntegers M)
    rw [hv2] at h
    exact h
  have huMval : (uM : BSD_Kbar43) = 2 * BSD_xCoord Q := rfl
  have hvMval : (vM : BSD_Kbar43) = 2 * BSD_yCoord Q := rfl
  have htMval : (tM : BSD_Kbar43) = 2 * BSD_xCoord T := rfl
  have hEQK : 2 * (2 * BSD_yCoord Q + 1) ^ 2
      = (2 * BSD_xCoord Q) ^ 3 - 2 * (2 * BSD_xCoord Q) ^ 2
        - 4 * (2 * BSD_xCoord Q) - 14 := by
    cases hQc : Q with
    | zero => exact absurd hQc hQ0
    | some xQ yQ hQ' =>
      have hEq : yQ ^ 2 + yQ = xQ ^ 3 - xQ ^ 2 - xQ - 2 := by
        have h1 := hQ'.1
        rw [WeierstrassCurve.Affine.equation_iff] at h1
        rw [BSD_Ebar_a1, BSD_Ebar_a3, ha2, ha4, ha6] at h1
        linear_combination h1
      show 2 * (2 * yQ + 1) ^ 2
          = (2 * xQ) ^ 3 - 2 * (2 * xQ) ^ 2 - 4 * (2 * xQ) - 14
      linear_combination 8 * hEq
  have hA_M : (τ uM - tM) * (uM - tM) = 3 * tM ^ 2 - 4 * tM - 4 := by
    rw [hτdef]
    apply_fun (algebraMap M BSD_Kbar43) using (algebraMap M BSD_Kbar43).injective
    simp only [map_sub, map_mul, map_pow, map_ofNat,
      IntermediateField.algebraMap_apply, BSD_restrictHom_apply_coe]
    have e2 : σ (2 : BSD_Kbar43) = (2 : BSD_Kbar43) := map_ofNat _ _
    rw [huMval, htMval, map_mul, e2, ← BSD_xCoord_galois, hσQ]
    exact hMob.1
  have hB_M : (τ vM + 1) * (uM - tM) ^ 2
      = -(vM + 1) * (3 * tM ^ 2 - 4 * tM - 4) := by
    rw [hτdef]
    apply_fun (algebraMap M BSD_Kbar43) using (algebraMap M BSD_Kbar43).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one,
      IntermediateField.algebraMap_apply, BSD_restrictHom_apply_coe]
    have e2 : σ (2 : BSD_Kbar43) = (2 : BSD_Kbar43) := map_ofNat _ _
    rw [hvMval, huMval, htMval, map_mul, e2, ← BSD_yCoord_galois, hσQ]
    exact hMob.2
  have hC_M : 2 * (vM + 1) ^ 2 = uM ^ 3 - 2 * uM ^ 2 - 4 * uM - 14 := by
    apply_fun (algebraMap M BSD_Kbar43) using (algebraMap M BSD_Kbar43).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_one]
    rw [IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply,
      IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply,
      IntermediateField.algebraMap_apply]
    exact hEQK
  have hψM0 : tM ^ 3 - 2 * tM ^ 2 - 4 * tM - 14 = 0 := by
    apply_fun (algebraMap M BSD_Kbar43) using (algebraMap M BSD_Kbar43).injective
    simp only [map_sub, map_mul, map_pow, map_zero]
    rw [IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply,
      IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply]
    exact hψTK
  have hzero_le : ∀ w : WithZero (Multiplicative ℤ), 0 ≤ w := fun w => bot_le
  have hval_add_gt : ∀ {x y : M}, v.valuation M y < v.valuation M x →
      v.valuation M (x + y) = v.valuation M x := by
    intro x y h
    have h' := BSD_val_add_eq_of_lt (v.valuation M) h
    rwa [add_comm y x] at h'
  set a : WithZero (Multiplicative ℤ) := v.valuation M uM with hadef
  set bb : WithZero (Multiplicative ℤ) := v.valuation M (uM - tM) with hbdef
  have hprod : v.valuation M (τ uM - tM) * bb = 1 :=
    (map_mul (v.valuation M) _ _).symm.trans ((congrArg _ hA_M).trans hvψM)
  have hτu : v.valuation M (τ uM) = v.valuation M uM :=
    BSD_valuation_smul_invariant h𝔓0prime h𝔓0ne hτ uM
  have hc : v.valuation M tM ≤ 1 := hvt
  by_cases hb1 : bb < 1
  · exfalso
    have hXgt : 1 < v.valuation M (τ uM - tM) := by
      by_contra hle
      push_neg at hle
      have hcon : v.valuation M (τ uM - tM) * bb ≤ bb := by
        have h := mul_le_mul_of_nonneg_right hle (hzero_le bb)
        rwa [one_mul] at h
      rw [hprod] at hcon
      exact absurd hcon (not_le.mpr hb1)
    have ha1 : a = v.valuation M (τ uM - tM) := by
      have h := hval_add_gt (x := τ uM - tM) (y := tM) (lt_of_le_of_lt hc hXgt)
      have h2 : (τ uM - tM) + tM = τ uM := sub_add_cancel _ _
      rw [h2] at h
      exact hτu.symm.trans h
    have ha2 : (1 : WithZero (Multiplicative ℤ)) < a := ha1 ▸ hXgt
    have hb2 : bb = a :=
      BSD_val_sub_eq_of_gt (v.valuation M) (lt_of_le_of_lt hc ha2)
    rw [← hb2] at ha2
    exact absurd ha2 (not_lt.mpr hb1.le)
  · by_cases hb2 : 1 < bb
    · exfalso
      have hXlt : v.valuation M (τ uM - tM) < 1 := by
        by_contra hle
        push_neg at hle
        have hcon : bb ≤ v.valuation M (τ uM - tM) * bb := by
          have h := mul_le_mul_of_nonneg_right hle (hzero_le bb)
          rwa [one_mul] at h
        rw [hprod] at hcon
        exact absurd hcon (not_le.mpr hb2)
      have ha1 : a = bb := by
        have h := hval_add_gt (x := uM - tM) (y := tM) (lt_of_le_of_lt hc hb2)
        have h2 : (uM - tM) + tM = uM := sub_add_cancel _ _
        rw [h2] at h
        exact h
      have ha2 : (1 : WithZero (Multiplicative ℤ)) < a := by
        rw [ha1]; exact hb2
      have hX2 : v.valuation M (τ uM - tM) = a := by
        have hlt : v.valuation M tM < v.valuation M (τ uM) := by
          rw [hτu]
          exact lt_of_le_of_lt hc ha2
        have h := BSD_val_sub_eq_of_gt (v.valuation M) hlt
        rwa [hτu] at h
      rw [hX2, ha1] at hprod
      have hgt : (1 : WithZero (Multiplicative ℤ)) < bb * bb := by
        have h := mul_lt_mul'' hb2 hb2 zero_le_one zero_le_one
        rwa [one_mul] at h
      rw [hprod] at hgt
      exact lt_irrefl _ hgt
    · have hb1eq : bb = 1 := le_antisymm (not_lt.mp hb2) (not_lt.mp hb1)
      by_cases ha1 : 1 < a
      · exfalso
        have hb2' : bb = a :=
          BSD_val_sub_eq_of_gt (v.valuation M) (lt_of_le_of_lt hc ha1)
        rw [hb1eq] at hb2'
        rw [← hb2'] at ha1
        exact lt_irrefl _ ha1
      · have ha1' : a ≤ 1 := not_lt.mp ha1
        have hub_add : ∀ x y : M, v.valuation M x ≤ 1 → v.valuation M y ≤ 1 →
            v.valuation M (x + y) ≤ 1 := by
          intro x y hx hy
          have h := (v.valuation M).map_add_le_max' x y
          exact le_trans h (max_le hx hy)
        have hub_sub : ∀ x y : M, v.valuation M x ≤ 1 → v.valuation M y ≤ 1 →
            v.valuation M (x - y) ≤ 1 := by
          intro x y hx hy
          have hneg : v.valuation M (-y) ≤ 1 := by
            have e : v.valuation M (-y) = v.valuation M y := (v.valuation M).map_neg y
            rwa [e]
          have h := hub_add x (-y) hx hneg
          have e : x - y = x + -y := sub_eq_add_neg x y
          rwa [e]
        have hpow2 : ∀ x : M, v.valuation M x ≤ 1 → v.valuation M (x ^ 2) ≤ 1 := by
          intro x hx
          have hpp : v.valuation M (x ^ 2)
              = v.valuation M x * v.valuation M x := by
            have e : x ^ 2 = x * x := pow_two x
            rw [e]; exact map_mul _ _ _
          rw [hpp]
          have h := mul_le_mul hx hx (hzero_le _) zero_le_one
          rwa [one_mul] at h
        have hmul : ∀ x y : M, v.valuation M x ≤ 1 → v.valuation M y ≤ 1 →
            v.valuation M (x * y) ≤ 1 := by
          intro x y hx hy
          have hpp : v.valuation M (x * y)
              = v.valuation M x * v.valuation M y := map_mul _ _ _
          rw [hpp]
          have h := mul_le_mul hx hy (hzero_le _) zero_le_one
          rwa [one_mul] at h
        have ha1'' : v.valuation M uM ≤ 1 := ha1'
        have h4 : v.valuation M (4 : M) ≤ 1 := by
          have h44 : (4 : M) = 2 * 2 := by norm_num
          rw [h44]
          exact hmul 2 2 (le_of_eq hv2M) (le_of_eq hv2M)
        have hg : v.valuation M
            (uM ^ 2 + uM * tM + tM ^ 2 - 2 * uM - 2 * tM - 4) ≤ 1 :=
          hub_sub _ _ (hub_sub _ _ (hub_sub _ _
            (hub_add _ _ (hub_add _ _ (hpow2 uM ha1'') (hmul uM tM ha1'' hc))
              (hpow2 tM hc))
            (hmul 2 uM (le_of_eq hv2M) ha1''))
            (hmul 2 tM (le_of_eq hv2M) hc)) h4
        have hC2 : 2 * (vM + 1) ^ 2
            = (uM - tM) * (uM ^ 2 + uM * tM + tM ^ 2 - 2 * uM - 2 * tM - 4) := by
          linear_combination hC_M + hψM0
        have hb1' : v.valuation M (uM - tM) ≤ 1 := le_of_eq hb1eq
        have hle : v.valuation M (2 * (vM + 1) ^ 2) ≤ 1 := by
          have hmul2 : v.valuation M
                ((uM - tM) * (uM ^ 2 + uM * tM + tM ^ 2 - 2 * uM - 2 * tM - 4))
              = v.valuation M (uM - tM) * v.valuation M
                (uM ^ 2 + uM * tM + tM ^ 2 - 2 * uM - 2 * tM - 4) := map_mul _ _ _
          have hle1 : v.valuation M (uM - tM) * v.valuation M
                (uM ^ 2 + uM * tM + tM ^ 2 - 2 * uM - 2 * tM - 4) ≤ 1 := by
            have h := mul_le_mul hb1' hg (hzero_le _) zero_le_one
            rwa [one_mul] at h
          rw [hC2, hmul2]
          exact hle1
        have hle2 : v.valuation M ((vM + 1) ^ 2) ≤ 1 := by
          have h := hle
          have hmul2 : v.valuation M (2 * (vM + 1) ^ 2)
              = v.valuation M (2 : M) * v.valuation M ((vM + 1) ^ 2) :=
            map_mul _ _ _
          rw [hmul2, hv2M, one_mul] at h
          exact h
        have hle3 : v.valuation M (vM + 1) ≤ 1 := by
          by_contra hgt
          push_neg at hgt
          have h := mul_lt_mul'' hgt hgt zero_le_one zero_le_one
          rw [one_mul] at h
          have hle2' : v.valuation M (vM + 1) * v.valuation M (vM + 1) ≤ 1 := by
            have hpp : v.valuation M ((vM + 1) ^ 2)
                = v.valuation M (vM + 1) * v.valuation M (vM + 1) := by
              have e : (vM + 1) ^ 2 = (vM + 1) * (vM + 1) := pow_two _
              rw [e]; exact map_mul _ _ _
            rwa [hpp] at hle2
          exact absurd hle2' (not_le.mpr h)
        have hvMle : v.valuation M vM ≤ 1 := by
          have h := hub_sub (vM + 1) 1 hle3 (le_of_eq (map_one _))
          have e : vM + 1 - 1 = vM := by simp
          rwa [e] at h
        obtain ⟨Z, X, Y, hZu, hZv, hnotall⟩ :=
          BSD_scaled_triple_at_prime h𝔓0prime h𝔓0ne uM vM
        have hτX : (Ideal.Quotient.mk 𝔓0) (τ • X) = (Ideal.Quotient.mk 𝔓0) X :=
          Ideal.Quotient.eq.mpr (Ideal.mem_inertia.mp hτ X)
        have hτY : (Ideal.Quotient.mk 𝔓0) (τ • Y) = (Ideal.Quotient.mk 𝔓0) Y :=
          Ideal.Quotient.eq.mpr (Ideal.mem_inertia.mp hτ Y)
        have hτZ : (Ideal.Quotient.mk 𝔓0) (τ • Z) = (Ideal.Quotient.mk 𝔓0) Z :=
          Ideal.Quotient.eq.mpr (Ideal.mem_inertia.mp hτ Z)
        have hτZu : τ ((Z : M)) * τ uM = τ ((X : M)) := by
          rw [← hZu]
          exact (map_mul τ _ _).symm
        have hτZv : τ ((Z : M)) * τ vM = τ ((Y : M)) := by
          rw [← hZv]
          exact (map_mul τ _ _).symm
        have htIcoe : ((tI : NumberField.RingOfIntegers M) : M) = tM := rfl
        have hψIcoe : ((ψI : NumberField.RingOfIntegers M) : M)
            = 3 * tM ^ 2 - 4 * tM - 4 := rfl
        have hR1id : (τ • X - tI * (τ • Z)) * (X - tI * Z) = ψI * (τ • Z * Z) := by
          apply Subtype.ext
          show (((τ • X : NumberField.RingOfIntegers M) : M)
              - (tI : M) * ((τ • Z : NumberField.RingOfIntegers M) : M))
              * ((X : M) - (tI : M) * (Z : M))
              = (ψI : M) * (((τ • Z : NumberField.RingOfIntegers M) : M) * (Z : M))
          rw [BSD_gal_smul_coe, BSD_gal_smul_coe, htIcoe, hψIcoe, ← hτZu, ← hZu]
          linear_combination (τ ((Z : M)) * (Z : M)) * hA_M
        have hB1id : (τ • Y + τ • Z) * (X - tI * Z) ^ 2
            = -((Y + Z) * ψI * (τ • Z * Z)) := by
          apply Subtype.ext
          show (((τ • Y : NumberField.RingOfIntegers M) : M)
              + ((τ • Z : NumberField.RingOfIntegers M) : M))
              * ((X : M) - (tI : M) * (Z : M)) ^ 2
              = -(((Y : M) + (Z : M)) * (ψI : M)
                * (((τ • Z : NumberField.RingOfIntegers M) : M) * (Z : M)))
          rw [BSD_gal_smul_coe, BSD_gal_smul_coe, htIcoe, hψIcoe, ← hτZv, ← hZu, ← hZv]
          linear_combination (τ ((Z : M)) * (Z : M) ^ 2) * hB_M
        have hC1id : 2 * (Y + Z) ^ 2 * Z
            = X ^ 3 - 2 * X ^ 2 * Z - 4 * X * Z ^ 2 - 14 * Z ^ 3 := by
          apply Subtype.ext
          show 2 * ((Y : M) + (Z : M)) ^ 2 * (Z : M)
              = (X : M) ^ 3 - 2 * (X : M) ^ 2 * (Z : M) - 4 * (X : M) * (Z : M) ^ 2
                - 14 * (Z : M) ^ 3
          rw [← hZu, ← hZv]
          linear_combination ((Z : M) ^ 3) * hC_M
        have hR1' : ((Ideal.Quotient.mk 𝔓0) X - (Ideal.Quotient.mk 𝔓0) tI
              * (Ideal.Quotient.mk 𝔓0) Z) ^ 2
            = (Ideal.Quotient.mk 𝔓0) ψI * ((Ideal.Quotient.mk 𝔓0) Z) ^ 2 := by
          have h := congrArg (Ideal.Quotient.mk 𝔓0) hR1id
          simp only [map_mul, map_sub, hτX, hτZ] at h
          linear_combination h
        have hB' : ((Ideal.Quotient.mk 𝔓0) Y + (Ideal.Quotient.mk 𝔓0) Z)
              * ((Ideal.Quotient.mk 𝔓0) X - (Ideal.Quotient.mk 𝔓0) tI
                * (Ideal.Quotient.mk 𝔓0) Z) ^ 2
            = -(((Ideal.Quotient.mk 𝔓0) Y + (Ideal.Quotient.mk 𝔓0) Z)
              * (Ideal.Quotient.mk 𝔓0) ψI * ((Ideal.Quotient.mk 𝔓0) Z) ^ 2) := by
          have h := congrArg (Ideal.Quotient.mk 𝔓0) hB1id
          simp only [map_mul, map_sub, map_add, map_pow, map_neg, hτY, hτZ] at h
          linear_combination h
        have hC' : 2 * ((Ideal.Quotient.mk 𝔓0) Y + (Ideal.Quotient.mk 𝔓0) Z) ^ 2
              * (Ideal.Quotient.mk 𝔓0) Z
            = (Ideal.Quotient.mk 𝔓0) X ^ 3 - 2 * (Ideal.Quotient.mk 𝔓0) X ^ 2
                * (Ideal.Quotient.mk 𝔓0) Z - 4 * (Ideal.Quotient.mk 𝔓0) X
                * ((Ideal.Quotient.mk 𝔓0) Z) ^ 2
                - 14 * ((Ideal.Quotient.mk 𝔓0) Z) ^ 3 := by
          have h := congrArg (Ideal.Quotient.mk 𝔓0) hC1id
          simp only [map_mul, map_add, map_sub, map_pow, map_ofNat] at h
          linear_combination h
        have hψIeq : ψI = 3 * tI ^ 2 - 4 * tI - 4 := Subtype.ext rfl
        have hψ'bar : (Ideal.Quotient.mk 𝔓0) ψI
            = 3 * ((Ideal.Quotient.mk 𝔓0) tI) ^ 2 - 4 * (Ideal.Quotient.mk 𝔓0) tI
              - 4 := by
          rw [hψIeq]
          simp only [map_sub, map_mul, map_pow, map_ofNat]
        have hψ'ne : (Ideal.Quotient.mk 𝔓0) ψI ≠ 0 :=
          fun h => hψInot (Ideal.Quotient.eq_zero_iff_mem.mp h)
        have hψT : ((Ideal.Quotient.mk 𝔓0) tI) ^ 3
              - 2 * ((Ideal.Quotient.mk 𝔓0) tI) ^ 2
              - 4 * (Ideal.Quotient.mk 𝔓0) tI - 14 = 0 := by
          have hψTI : tI ^ 3 - 2 * tI ^ 2 - 4 * tI - 14 = 0 := Subtype.ext hψM0
          have h := congrArg (Ideal.Quotient.mk 𝔓0) hψTI
          simpa only [map_sub, map_mul, map_pow, map_ofNat, map_zero] using h
        have hchar_gen : ∀ (p m : ℕ),
            (3718 : BSD_IntClosureK) = (m : BSD_IntClosureK) * (p : BSD_IntClosureK) →
            ((p : NumberField.RingOfIntegers M ⧸ 𝔓0)) ≠ 0 := by
          intro p m hfac hp0
          have hpeq : ((p : NumberField.RingOfIntegers M ⧸ 𝔓0))
              = (Ideal.Quotient.mk 𝔓0) (p : NumberField.RingOfIntegers M) :=
            (map_natCast _ _).symm
          rw [hpeq, Ideal.Quotient.eq_zero_iff_mem] at hp0
          have hpK : (p : BSD_IntClosureK) ∈ 𝔓t := by
            have h := Ideal.mem_comap.mp hp0
            rwa [map_natCast] at h
          have h3718 : (3718 : BSD_IntClosureK) ∈ 𝔓t := by
            rw [hfac]
            exact BSD_mul_mem_of_mem_right _ hpK
          exact BSD_3718_not_mem h𝔭 hS' h3718
        have h2k : ((2 : ℕ) : NumberField.RingOfIntegers M ⧸ 𝔓0) ≠ 0 :=
          hchar_gen 2 1859 (by norm_num)
        have h11k : ((11 : ℕ) : NumberField.RingOfIntegers M ⧸ 𝔓0) ≠ 0 :=
          hchar_gen 11 338 (by norm_num)
        have h13k : ((13 : ℕ) : NumberField.RingOfIntegers M ⧸ 𝔓0) ≠ 0 :=
          hchar_gen 13 286 (by norm_num)
        have h2fac : 2 * ((Ideal.Quotient.mk 𝔓0) Y + (Ideal.Quotient.mk 𝔓0) Z)
              * (Ideal.Quotient.mk 𝔓0) ψI * ((Ideal.Quotient.mk 𝔓0) Z) ^ 2
            = 0 := by
          linear_combination hB' - ((Ideal.Quotient.mk 𝔓0) Y
            + (Ideal.Quotient.mk 𝔓0) Z) * hR1'
        have hfac0 : ((Ideal.Quotient.mk 𝔓0) Y + (Ideal.Quotient.mk 𝔓0) Z)
              * ((Ideal.Quotient.mk 𝔓0) Z) ^ 2 = 0 := by
          have h2fac' : (2 * (Ideal.Quotient.mk 𝔓0) ψI)
              * (((Ideal.Quotient.mk 𝔓0) Y + (Ideal.Quotient.mk 𝔓0) Z)
                * ((Ideal.Quotient.mk 𝔓0) Z) ^ 2) = 0 := by
            linear_combination h2fac
          exact (mul_eq_zero.mp h2fac').resolve_left (mul_ne_zero h2k hψ'ne)
        haveI : 𝔓0.IsMaximal := h𝔓0prime.isMaximal h𝔓0ne
        letI : Field (NumberField.RingOfIntegers M ⧸ 𝔓0) :=
          Ideal.Quotient.field 𝔓0
        rcases mul_eq_zero.mp hfac0 with hYZ | hZ2
        · set uq : NumberField.RingOfIntegers M ⧸ 𝔓0 :=
            (Ideal.Quotient.mk 𝔓0) X / (Ideal.Quotient.mk 𝔓0) Z with huqdef
          have hzmk : (Ideal.Quotient.mk 𝔓0) Z ≠ 0 := by
            intro hZ0
            have hZmem : Z ∈ 𝔓0 := Ideal.Quotient.eq_zero_iff_mem.mp hZ0
            have hXmem : X ∈ 𝔓0 := by
              have h := hR1'
              rw [hZ0] at h
              simp only [map_zero, mul_zero, sub_zero, zero_mul] at h
              rw [zero_pow (show (2 : ℕ) ≠ 0 by norm_num), mul_zero] at h
              have hX0 : (Ideal.Quotient.mk 𝔓0) X = 0 :=
                (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp h
              exact Ideal.Quotient.eq_zero_iff_mem.mp hX0
            have hYnot : Y ∉ 𝔓0 := fun hY => hnotall ⟨hXmem, hY, hZmem⟩
            have hZ0' : Z ≠ 0 := by
              intro hZ
              apply hYnot
              have h2 : (Y : M) = 0 := by
                rw [← hZv, hZ]
                simp
              have h3 : Y = 0 := Subtype.ext h2
              rw [h3]
              exact Ideal.zero_mem _
            have h1 : v.intValuation Z ≤ WithZero.exp (-((1 : ℕ) : ℤ)) :=
              (IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem v Z 1).mpr
                (by rwa [pow_one])
            have h1' : v.intValuation Z ≤ WithZero.exp (-1 : ℤ) := h1
            have hvZ : v.valuation M (Z : M) < 1 := by
              rw [hvcoe]
              refine lt_of_le_of_lt h1' ?_
              have hlt : WithZero.exp (-1 : ℤ) < WithZero.exp (0 : ℤ) :=
                WithZero.exp_lt_exp.mpr (by norm_num)
              rwa [WithZero.exp_zero] at hlt
            have hvY : v.valuation M (Y : M) = 1 := by
              rw [hvcoe,
                IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl]
              exact hYnot
            have hprodZ : v.valuation M (Z : M) * v.valuation M vM = 1 :=
              (map_mul _ _ _).symm.trans ((congrArg _ hZv).trans hvY)
            have hle : (1 : WithZero (Multiplicative ℤ))
                ≤ v.valuation M (Z : M) := by
              have h2 := mul_le_mul_of_nonneg_left hvMle
                (hzero_le (v.valuation M (Z : M)))
              rwa [hprodZ, mul_one] at h2
            exact absurd hvZ (not_lt.mpr hle)
          have hA : (uq - (Ideal.Quotient.mk 𝔓0) tI) ^ 2
              = 3 * ((Ideal.Quotient.mk 𝔓0) tI) ^ 2 - 4 * (Ideal.Quotient.mk 𝔓0) tI
                - 4 := by
            have h1 : uq - (Ideal.Quotient.mk 𝔓0) tI
                = ((Ideal.Quotient.mk 𝔓0) X - (Ideal.Quotient.mk 𝔓0) tI
                  * (Ideal.Quotient.mk 𝔓0) Z) / (Ideal.Quotient.mk 𝔓0) Z := by
              rw [huqdef]
              field_simp
            have hzmk2 : ((Ideal.Quotient.mk 𝔓0) Z) ^ 2 ≠ 0 := pow_ne_zero 2 hzmk
            have hdp : (((Ideal.Quotient.mk 𝔓0) X - (Ideal.Quotient.mk 𝔓0) tI
                * (Ideal.Quotient.mk 𝔓0) Z) / (Ideal.Quotient.mk 𝔓0) Z) ^ 2
                = ((Ideal.Quotient.mk 𝔓0) X - (Ideal.Quotient.mk 𝔓0) tI
                  * (Ideal.Quotient.mk 𝔓0) Z) ^ 2
                  / ((Ideal.Quotient.mk 𝔓0) Z) ^ 2 := div_pow _ _ _
            rw [h1, hdp, hR1', hψ'bar, mul_div_assoc, div_self hzmk2, mul_one]
          have hψQ : uq ^ 3 - 2 * uq ^ 2 - 4 * uq - 14 = 0 := by
            have h3 : (Ideal.Quotient.mk 𝔓0) X ^ 3
                  - 2 * (Ideal.Quotient.mk 𝔓0) X ^ 2 * (Ideal.Quotient.mk 𝔓0) Z
                  - 4 * (Ideal.Quotient.mk 𝔓0) X * ((Ideal.Quotient.mk 𝔓0) Z) ^ 2
                  - 14 * ((Ideal.Quotient.mk 𝔓0) Z) ^ 3 = 0 := by
              have h := hC'
              rw [hYZ] at h
              linear_combination -h
            have h5 : uq ^ 3 - 2 * uq ^ 2 - 4 * uq - 14
                = ((Ideal.Quotient.mk 𝔓0) X ^ 3
                  - 2 * (Ideal.Quotient.mk 𝔓0) X ^ 2 * (Ideal.Quotient.mk 𝔓0) Z
                  - 4 * (Ideal.Quotient.mk 𝔓0) X * ((Ideal.Quotient.mk 𝔓0) Z) ^ 2
                  - 14 * ((Ideal.Quotient.mk 𝔓0) Z) ^ 3)
                  / ((Ideal.Quotient.mk 𝔓0) Z) ^ 3 := by
              rw [huqdef]
              field_simp
            rw [h5, h3]
            exact zero_div _
          have hne : uq - (Ideal.Quotient.mk 𝔓0) tI ≠ 0 := by
            intro hδ
            apply hψ'ne
            have h := hA
            rw [hδ, zero_pow (show (2 : ℕ) ≠ 0 by norm_num)] at h
            exact hψ'bar.trans h.symm
          have hdiff : uq ^ 2 + uq * (Ideal.Quotient.mk 𝔓0) tI
                + ((Ideal.Quotient.mk 𝔓0) tI) ^ 2 - 2 * uq
                - 2 * (Ideal.Quotient.mk 𝔓0) tI - 4 = 0 := by
            have h0 : (uq - (Ideal.Quotient.mk 𝔓0) tI)
                * (uq ^ 2 + uq * (Ideal.Quotient.mk 𝔓0) tI
                  + ((Ideal.Quotient.mk 𝔓0) tI) ^ 2 - 2 * uq
                  - 2 * (Ideal.Quotient.mk 𝔓0) tI - 4) = 0 := by
              linear_combination hψQ - hψT
            exact (mul_eq_zero.mp h0).resolve_left hne
          have hδ2 : 2 * (uq - (Ideal.Quotient.mk 𝔓0) tI)
                + 3 * (Ideal.Quotient.mk 𝔓0) tI - 2 = 0 := by
            have h0 : (uq - (Ideal.Quotient.mk 𝔓0) tI)
                * (2 * (uq - (Ideal.Quotient.mk 𝔓0) tI)
                  + 3 * (Ideal.Quotient.mk 𝔓0) tI - 2) = 0 := by
              linear_combination hdiff + hA
            exact (mul_eq_zero.mp h0).resolve_left hne
          by_cases h3k : (3 : NumberField.RingOfIntegers M ⧸ 𝔓0) = 0
          · have h3t : (3 : NumberField.RingOfIntegers M ⧸ 𝔓0)
                * (Ideal.Quotient.mk 𝔓0) tI = 0 := by rw [h3k, zero_mul]
            have hδeq : 2 * (uq - (Ideal.Quotient.mk 𝔓0) tI) = 2 := by
              linear_combination hδ2 - h3t
            have hδ1 : uq - (Ideal.Quotient.mk 𝔓0) tI = 1 := by
              have h2δ' : (2 : NumberField.RingOfIntegers M ⧸ 𝔓0)
                  * (uq - (Ideal.Quotient.mk 𝔓0) tI)
                  = (2 : NumberField.RingOfIntegers M ⧸ 𝔓0) * 1 := by
                rw [mul_one]
                exact hδeq
              exact mul_left_cancel₀ h2k h2δ'
            have e1 : (1 : NumberField.RingOfIntegers M ⧸ 𝔓0)
                = 3 * ((Ideal.Quotient.mk 𝔓0) tI) ^ 2
                  - 4 * (Ideal.Quotient.mk 𝔓0) tI - 4 := by
              have h := hA
              rw [hδ1] at h
              simpa using h
            have h3t2 : (3 : NumberField.RingOfIntegers M ⧸ 𝔓0)
                * ((Ideal.Quotient.mk 𝔓0) tI) ^ 2 = 0 := by rw [h3k, zero_mul]
            have e2 : (1 : NumberField.RingOfIntegers M ⧸ 𝔓0)
                = -4 * (Ideal.Quotient.mk 𝔓0) tI - 4 := by
              linear_combination e1 + h3t2
            have huqt : (Ideal.Quotient.mk 𝔓0) tI = 1 := by
              linear_combination e2 - ((Ideal.Quotient.mk 𝔓0) tI + 2) * h3k
            have h19 : (19 : NumberField.RingOfIntegers M ⧸ 𝔓0) = 0 := by
              rw [huqt] at hψT
              linear_combination -hψT
            have h19eq : (19 : NumberField.RingOfIntegers M ⧸ 𝔓0) = 1 := by
              have h18 : (19 : NumberField.RingOfIntegers M ⧸ 𝔓0)
                  = 6 * (3 : NumberField.RingOfIntegers M ⧸ 𝔓0) + 1 := by norm_num
              rw [h18, h3k, mul_zero, zero_add]
            rw [h19eq] at h19
            exact one_ne_zero h19
          · have hquad : 3 * ((Ideal.Quotient.mk 𝔓0) tI) ^ 2
                - 4 * (Ideal.Quotient.mk 𝔓0) tI - 20 = 0 := by
              have h2δ : 2 * (uq - (Ideal.Quotient.mk 𝔓0) tI)
                  = 2 - 3 * (Ideal.Quotient.mk 𝔓0) tI := by
                linear_combination hδ2
              have hsq : (2 * (uq - (Ideal.Quotient.mk 𝔓0) tI)) ^ 2
                  = (2 - 3 * (Ideal.Quotient.mk 𝔓0) tI) ^ 2 := by rw [h2δ]
              linear_combination hsq - 4 * hA
            have h16 : 16 * (Ideal.Quotient.mk 𝔓0) tI = 166 := by
              linear_combination 9 * hψT - (3 * (Ideal.Quotient.mk 𝔓0) tI - 2) * hquad
            have h16sq : (16 * (Ideal.Quotient.mk 𝔓0) tI) ^ 2 = 166 ^ 2 := by
              rw [h16]
            have hfin : (66924 : NumberField.RingOfIntegers M ⧸ 𝔓0) = 0 := by
              linear_combination 256 * hquad - 3 * h16sq + 64 * h16
            have h66924 : (66924 : NumberField.RingOfIntegers M ⧸ 𝔓0) ≠ 0 := by
              have hfac : (66924 : NumberField.RingOfIntegers M ⧸ 𝔓0)
                  = (2 : NumberField.RingOfIntegers M ⧸ 𝔓0) ^ 2
                    * (3 : NumberField.RingOfIntegers M ⧸ 𝔓0) ^ 2
                    * (11 : NumberField.RingOfIntegers M ⧸ 𝔓0)
                    * (13 : NumberField.RingOfIntegers M ⧸ 𝔓0) ^ 2 := by norm_num
              rw [hfac]
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2k)
                (pow_ne_zero 2 h3k)) h11k) (pow_ne_zero 2 h13k)
            exact h66924 hfin
        · have hZ0 : (Ideal.Quotient.mk 𝔓0) Z = 0 :=
            (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp hZ2
          have hZmem : Z ∈ 𝔓0 := Ideal.Quotient.eq_zero_iff_mem.mp hZ0
          have hXmem : X ∈ 𝔓0 := by
            have h := hR1'
            rw [hZ0] at h
            simp only [map_zero, mul_zero, sub_zero, zero_mul] at h
            rw [zero_pow (show (2 : ℕ) ≠ 0 by norm_num), mul_zero] at h
            have hX0 : (Ideal.Quotient.mk 𝔓0) X = 0 :=
              (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp h
            exact Ideal.Quotient.eq_zero_iff_mem.mp hX0
          have hYnot : Y ∉ 𝔓0 := fun hY => hnotall ⟨hXmem, hY, hZmem⟩
          have hZ0' : Z ≠ 0 := by
            intro hZ
            apply hYnot
            have h2 : (Y : M) = 0 := by
              rw [← hZv, hZ]
              simp
            have h3 : Y = 0 := Subtype.ext h2
            rw [h3]
            exact Ideal.zero_mem _
          have h1 : v.intValuation Z ≤ WithZero.exp (-((1 : ℕ) : ℤ)) :=
            (IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem v Z 1).mpr
              (by rwa [pow_one])
          have h1' : v.intValuation Z ≤ WithZero.exp (-1 : ℤ) := h1
          have hvZ : v.valuation M (Z : M) < 1 := by
            rw [hvcoe]
            refine lt_of_le_of_lt h1' ?_
            have hlt : WithZero.exp (-1 : ℤ) < WithZero.exp (0 : ℤ) :=
              WithZero.exp_lt_exp.mpr (by norm_num)
            rwa [WithZero.exp_zero] at hlt
          have hvY : v.valuation M (Y : M) = 1 := by
            rw [hvcoe,
              IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl]
            exact hYnot
          have hprodZ : v.valuation M (Z : M) * v.valuation M vM = 1 :=
            (map_mul _ _ _).symm.trans ((congrArg _ hZv).trans hvY)
          have hle : (1 : WithZero (Multiplicative ℤ))
              ≤ v.valuation M (Z : M) := by
            have h2 := mul_le_mul_of_nonneg_left hvMle
              (hzero_le (v.valuation M (Z : M)))
            rwa [hprodZ, mul_one] at h2
          exact absurd hvZ (not_lt.mpr hle)

open Classical in
/-- **Deliverable 3 (fact (ii) in projective form).** Let `𝔓t` be a
    prime of `BSD_IntClosureK` whose contraction to `BSD_K43` is prime
    and does not lie above `{2, 11, 13}`. Then every inertia element
    at `𝔓t` fixes every halving of every fixed point: if `P` is fixed
    by the decomposition group at `𝔓t`, `2 • Q = P`, and
    `σ ∈ 𝔓t.inertia`, then `σ Q = Q`. -/
theorem BSD_inertia_fixes_halving {𝔓t : Ideal BSD_IntClosureK} (h𝔓t : 𝔓t.IsPrime)
    (h𝔭 : (BSD_contractedPrimeK43 𝔓t).IsPrime)
    (hS : BSD_contractedPrimeK43 𝔓t ∉ BSD_S43)
    {P : BSD_E143Points BSD_Kbar43} (hP : P ∈ BSD_fixedPoints (BSD_decompGroup 𝔓t))
    {Q : BSD_E143Points BSD_Kbar43} (hQ : 2 • Q = P)
    {σ : BSD_GK} (hσ : σ ∈ 𝔓t.inertia BSD_GK) :
    BSD_galoisAction σ Q = Q := by
  classical
  have ha2 : BSD_Ebar.a₂ = -1 := by simp [BSD_Ebar, BSD_E143]
  have ha4 : BSD_Ebar.a₄ = -1 := by simp [BSD_Ebar, BSD_E143]
  have ha6 : BSD_Ebar.a₆ = -2 := by simp [BSD_Ebar, BSD_E143]
  have hS' : ∀ p ∈ ({2, 11, 13} : Finset ℕ),
      BSD_contractedPrimeK43 𝔓t ∉ Ideal.primesOver (Ideal.span {((p : ℤ))})
        (NumberField.RingOfIntegers BSD_K43) :=
    fun p hp hmem => hS (BSD_mem_S43_iff.mpr ⟨p, hp, hmem⟩)
  have hσP : BSD_galoisAction σ P = P :=
    BSD_mem_fixedPoints.mp hP ⟨σ, BSD_inertia_le_decompGroup 𝔓t hσ⟩
  obtain ⟨T, hTdef⟩ : ∃ T : BSD_E143Points BSD_Kbar43,
      T = BSD_galoisAction σ Q - Q := ⟨_, rfl⟩
  have h2T : 2 • T = 0 := by
    rw [hTdef, BSD_two_smul_galois_sub, hQ, hσP, sub_self]
  have hσQ : BSD_galoisAction σ Q = Q + T := by
    rw [hTdef]
    exact (add_sub_cancel Q (BSD_galoisAction σ Q)).symm
  by_cases hT0 : T = 0
  · rw [hσQ, hT0, add_zero]
  · exfalso
    have hσT : BSD_galoisAction σ T = T :=
      congrArg Subtype.val
        (BSD_inertia_fixes_E2_GK_of_not_mem_S h𝔭 hS' hσ ⟨T, BSD_mem_E2.mpr h2T⟩)
    have hQ0 : Q ≠ 0 := by
      intro h
      apply hT0
      rw [hTdef, h]
      simp [map_zero]
    have hx : BSD_xCoord Q ≠ BSD_xCoord T := by
      intro hxc
      apply hT0
      cases hQc : Q with
      | zero => exact absurd hQc hQ0
      | some xQ yQ hQ' =>
        cases hTc : T with
        | zero => rfl
        | some xT yT hT' =>
          have hxT : xQ = xT := by
            rw [hQc, hTc] at hxc
            exact hxc
          have hEqQ : yQ ^ 2 + yQ = xQ ^ 3 - xQ ^ 2 - xQ - 2 := by
            have h1 := hQ'.1
            rw [WeierstrassCurve.Affine.equation_iff] at h1
            rw [BSD_Ebar_a1, BSD_Ebar_a3, ha2, ha4, ha6] at h1
            linear_combination h1
          have hEqT : yT ^ 2 + yT = xT ^ 3 - xT ^ 2 - xT - 2 := by
            have h1 := hT'.1
            rw [WeierstrassCurve.Affine.equation_iff] at h1
            rw [BSD_Ebar_a1, BSD_Ebar_a3, ha2, ha4, ha6] at h1
            linear_combination h1
          rw [← hxT] at hEqT
          have hfact : (yQ - yT) * (yQ + yT + 1) = 0 := by
            linear_combination hEqQ - hEqT
          rcases mul_eq_zero.mp hfact with h1 | h1
          · have hy : BSD_yCoord Q = BSD_yCoord T := by
              have h2 : yQ = yT := sub_eq_zero.mp h1
              rw [hQc, hTc]
              exact h2
            have hQT : Q = T := BSD_point_eq_of_coords hxc hy
            have hσQ' : BSD_galoisAction σ Q = Q := by rwa [← hQT] at hσT
            rw [← hTc, hTdef, hσQ', sub_self]
          · have hy2 : BSD_yCoord Q = BSD_yCoord (-T) := by
              rw [hQc, hTc, WeierstrassCurve.Affine.Point.neg_some]
              show yQ = BSD_Ebar.negY xT yT
              simp only [WeierstrassCurve.Affine.negY, BSD_Ebar_a1, BSD_Ebar_a3,
                zero_mul, sub_zero]
              linear_combination h1
            have hx2 : BSD_xCoord Q = BSD_xCoord (-T) := by
              rw [hQc, hTc, WeierstrassCurve.Affine.Point.neg_some]
              show xQ = xT
              exact hxT
            have hQneg : Q = -T := BSD_point_eq_of_coords hx2 hy2
            have hσQ' : BSD_galoisAction σ Q = Q := by
              calc BSD_galoisAction σ Q = BSD_galoisAction σ (-T) := by rw [hQneg]
              _ = -BSD_galoisAction σ T := map_neg _ _
              _ = -T := by rw [hσT]
              _ = Q := by rw [← hQneg]
            rw [← hTc, hTdef, hσQ', sub_self]
    have hMob := BSD_mobius_identities hQ0 h2T hT0 hx
    by_cases h𝔓tbot : 𝔓t = ⊥
    · subst h𝔓tbot
      exact hT0 (by rw [hTdef, BSD_inertia_bot_fixes hQ hσ hσP, sub_self])
    · exact BSD_inertia_fixes_halving_main h𝔓t h𝔭 hS hσ h𝔓tbot hTdef h2T hσQ hT0 hx

end

end Towers.BSD
