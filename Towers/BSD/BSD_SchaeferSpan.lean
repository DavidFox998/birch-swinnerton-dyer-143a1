/-
# BSD Schaefer span and coordinates (B-C1b3)

Formalize tree, pin v4.36.0. Model-internal.

The span of the seven S-unit basis classes of B-C1b1/B-C1b2
in the square-class group `Lˣ/Lˣ²`, their F₂-independence,
and the coordinate isomorphism of the span with
`(Fin 7 → ZMod 2)`. Independence is proved from the landed
data alone: the five prime factorisations of B-C1b2 kill
the five prime coordinates of a putative relation, the
norm sign kills the diagonal of the two unit coordinates,
and the residue of `ε` at `𝔭₁₃ₐ` (B-C1b2, lemma (b):
`ε ≡ 11`, a nonsquare mod `13`, while `−1 ≡ 12` is a
square) kills the last one. No generation statement is
made or used: the span is not claimed to exhaust the
S-unit square classes.

Honesty lines: model-internal, continuous part, global classes.
B-I1 OPEN including the span-cut identification.
(KLG)/(GEN₂) OPEN both directions; bypassed.
No h(L) = 1 statement in any form: no hypothesis, no cert socket.
The span-cut Selmer of B-C1c3 is not called "the" S-unit Selmer.
-/

import Towers.BSD.BSD_SchaeferSUnitPrimes

namespace Towers.BSD

/-- The seven S-unit basis units of `L`, in the cert order
    `[−1, ε, π₂, π₁₁ₐ, π₁₁_b, π₁₃ₐ, π₁₃_b]`. -/
noncomputable def BSD_SchaeferU_Q : Fin 7 → BSD_SchaeferL_Qˣ :=
  ![(-1), BSD_SchaeferEpsUnit_Q, BSD_SchaeferPi2Unit_Q,
    BSD_SchaeferPi11aUnit_Q, BSD_SchaeferPi11bUnit_Q,
    BSD_SchaeferPi13aUnit_Q, BSD_SchaeferPi13bUnit_Q]

/-- The seven basis elements as elements of `𝓞_L`, same order. -/
noncomputable def BSD_SchaeferUO_Q : Fin 7 → BSD_SchaeferOL_Q :=
  ![(-1), BSD_SchaeferEpsO_Q, BSD_SchaeferPi2O_Q,
    BSD_SchaeferPi11aO_Q, BSD_SchaeferPi11bO_Q,
    BSD_SchaeferPi13aO_Q, BSD_SchaeferPi13bO_Q]

/-- The `𝓞_L` basis elements coerce to the `L` basis units. -/
theorem BSD_SchaeferUO_coe_Q :
    ∀ i, (BSD_SchaeferUO_Q i : BSD_SchaeferL_Q)
      = (BSD_SchaeferU_Q i : BSD_SchaeferL_Q) := by
  intro i
  fin_cases i <;> simp [BSD_SchaeferU_Q, BSD_SchaeferUO_Q,
    BSD_SchaeferEpsO_Q, BSD_SchaeferPi2O_Q, BSD_SchaeferPi11aO_Q,
    BSD_SchaeferPi11bO_Q, BSD_SchaeferPi13aO_Q,
    BSD_SchaeferPi13bO_Q, BSD_SchaeferEpsUnit_Q,
    BSD_SchaeferPi2Unit_Q, BSD_SchaeferPi11aUnit_Q,
    BSD_SchaeferPi11bUnit_Q, BSD_SchaeferPi13aUnit_Q,
    BSD_SchaeferPi13bUnit_Q, BSD_SchaeferUnitOf_Q, Units.mk0] <;> rfl

/-- The class of a unit is `1` iff the unit is a square. -/
theorem BSD_SchaeferClassOf_eq_one_Q (u : BSD_SchaeferL_Qˣ) :
    BSD_SchaeferClassOf_Q u = 1 ↔ ∃ v, v * v = u := by
  unfold BSD_SchaeferClassOf_Q BSD_SchaeferSqClasses_Q
  rw [QuotientGroup.eq_one_iff, BSD_SchaeferSqSub_mem_Q]

/-- Every square class squares to `1`. -/
theorem BSD_SchaeferClassOf_sq_Q (u : BSD_SchaeferL_Qˣ) :
    (BSD_SchaeferClassOf_Q u) ^ 2 = 1 := by
  have h : BSD_SchaeferClassOf_Q (u * u) = 1 :=
    (BSD_SchaeferClassOf_eq_one_Q _).mpr ⟨u, rfl⟩
  have h2 : BSD_SchaeferClassOf_Q (u * u)
      = BSD_SchaeferClassOf_Q u * BSD_SchaeferClassOf_Q u :=
    map_mul (QuotientGroup.mk' _) u u
  rw [pow_two, ← h2]
  exact h

/-- The coordinate parametrization, multiplicative form:
    the product of the basis classes to the coordinate
    parities. -/
noncomputable def BSD_SchaeferP_Q (e : Fin 7 → ZMod 2) :
    BSD_SchaeferSqClasses_Q :=
  ∏ i, (BSD_SchaeferClassOf_Q (BSD_SchaeferU_Q i)) ^ (e i).val

theorem BSD_SchaeferP_zero_Q : BSD_SchaeferP_Q 0 = 1 := by
  simp [BSD_SchaeferP_Q]

theorem BSD_SchaeferP_add_Q (e f : Fin 7 → ZMod 2) :
    BSD_SchaeferP_Q (e + f) = BSD_SchaeferP_Q e * BSD_SchaeferP_Q f := by
  have hfac : ∀ (a b : ZMod 2) (g : BSD_SchaeferSqClasses_Q),
      g ^ 2 = 1 → g ^ (a + b).val = g ^ a.val * g ^ b.val := by
    intro a b g hg
    have hpow : ∀ k : ℕ, g ^ k = g ^ (k % 2) := by
      intro k
      conv_lhs => rw [← Nat.mod_add_div k 2]
      rw [pow_add, pow_mul, hg, one_pow, mul_one]
    rw [ZMod.val_add, ← hpow]
    exact pow_add g a.val b.val
  unfold BSD_SchaeferP_Q
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => hfac (e i) (f i) _
    (BSD_SchaeferClassOf_sq_Q _)

theorem BSD_SchaeferP_single_Q (i : Fin 7) :
    BSD_SchaeferP_Q (Pi.single i 1)
      = BSD_SchaeferClassOf_Q (BSD_SchaeferU_Q i) := by
  unfold BSD_SchaeferP_Q
  trans (BSD_SchaeferClassOf_Q (BSD_SchaeferU_Q i))
    ^ ((Pi.single i (1 : ZMod 2) : Fin 7 → ZMod 2) i).val
  · refine Finset.prod_eq_single i (fun j _ hj => ?_)
      (fun hi => absurd (Finset.mem_univ i) hi)
    rw [Pi.single_eq_of_ne hj, ZMod.val_zero, pow_zero]
  · rw [Pi.single_eq_same,
      show (1 : ZMod 2).val = 1 from by decide, pow_one]

/-- The coordinate parametrization as an additive map into
    the wrapped square-class group. -/
noncomputable def BSD_SchaeferCoordHom_Q :
    (Fin 7 → ZMod 2) →+ Additive BSD_SchaeferSqClasses_Q where
  toFun := fun e => Additive.ofMul (BSD_SchaeferP_Q e)
  map_zero' := by
    rw [BSD_SchaeferP_zero_Q]
    rfl
  map_add' := by
    intro e f
    show Additive.ofMul (BSD_SchaeferP_Q (e + f))
      = Additive.ofMul (BSD_SchaeferP_Q e * BSD_SchaeferP_Q f)
    rw [BSD_SchaeferP_add_Q]

/-- **The span** of the seven basis classes, as the range of
    the coordinate parametrization. -/
noncomputable def BSD_SchaeferSpan_Q :
    AddSubgroup (Additive BSD_SchaeferSqClasses_Q) :=
  AddMonoidHom.range BSD_SchaeferCoordHom_Q

/-- The coordinate map on a basis vector is the basis class. -/
theorem BSD_SchaeferCoordHom_single_Q (i : Fin 7) :
    BSD_SchaeferCoordHom_Q (Pi.single i 1)
      = Additive.ofMul (BSD_SchaeferClassOf_Q (BSD_SchaeferU_Q i)) :=
  congrArg Additive.ofMul (BSD_SchaeferP_single_Q i)

/-- Each basis class lies in the span. -/
theorem BSD_SchaeferClassOf_mem_span_Q (i : Fin 7) :
    Additive.ofMul (BSD_SchaeferClassOf_Q (BSD_SchaeferU_Q i))
      ∈ BSD_SchaeferSpan_Q :=
  ⟨Pi.single i 1, BSD_SchaeferCoordHom_single_Q i⟩

/-- **Independence**: the coordinate map is injective.  A
    relation `∏ uᵢ^{eᵢ} = w²` in `L` is killed coordinate by
    coordinate: integrality puts `w` in `𝓞_L`; the five
    prime factorisations of B-C1b2 force the prime
    coordinates to vanish; the norm sign forces the two unit
    coordinates to agree; and `−ε` is not a square, since
    its residue at `𝔭₁₃ₐ` is `−11 = 2` in `ZMod 13`. -/
theorem BSD_SchaeferCoordHom_injective_Q :
    Function.Injective BSD_SchaeferCoordHom_Q := by
  have key : ∀ e : Fin 7 → ZMod 2,
      BSD_SchaeferCoordHom_Q e = 0 → e = 0 := by
    intro e he
    have hP : BSD_SchaeferP_Q e = 1 := congrArg Additive.toMul he
    have hprod : BSD_SchaeferClassOf_Q
        (∏ i, (BSD_SchaeferU_Q i) ^ (e i).val) = 1 := by
      have h2 : BSD_SchaeferClassOf_Q
          (∏ i, (BSD_SchaeferU_Q i) ^ (e i).val)
          = ∏ i, (BSD_SchaeferClassOf_Q (BSD_SchaeferU_Q i))
              ^ (e i).val := by
        show (QuotientGroup.mk' BSD_SchaeferSqSub_Q)
            (∏ i, (BSD_SchaeferU_Q i) ^ (e i).val) = _
        rw [map_prod]
        exact Finset.prod_congr rfl fun i _ =>
          map_pow (QuotientGroup.mk' _) _ _
      unfold BSD_SchaeferP_Q at hP
      rw [h2]; exact hP
    obtain ⟨w, hw⟩ := (BSD_SchaeferClassOf_eq_one_Q _).mp hprod
    set W0 : BSD_SchaeferOL_Q :=
      ∏ i, (BSD_SchaeferUO_Q i) ^ (e i).val with hW0def
    have hbridge : ∀ i, algebraMap BSD_SchaeferOL_Q
        BSD_SchaeferL_Q (BSD_SchaeferUO_Q i)
        = (BSD_SchaeferU_Q i : BSD_SchaeferL_Q) :=
      fun i => BSD_SchaeferUO_coe_Q i
    have hW : (W0 : BSD_SchaeferL_Q)
        = ∏ i, (BSD_SchaeferU_Q i : BSD_SchaeferL_Q) ^ (e i).val := by
      show algebraMap BSD_SchaeferOL_Q BSD_SchaeferL_Q W0 = _
      rw [hW0def, map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [map_pow, hbridge i]
    have hwL : (w : BSD_SchaeferL_Q) ^ 2 = (W0 : BSD_SchaeferL_Q) := by
      have h1 : ((w * w : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
          = (W0 : BSD_SchaeferL_Q) := by
        rw [hw]
        calc ((∏ i, (BSD_SchaeferU_Q i) ^ (e i).val
              : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
            = ∏ i, (BSD_SchaeferU_Q i : BSD_SchaeferL_Q)
                ^ (e i).val := by
              show (Units.coeHom BSD_SchaeferL_Q)
                  (∏ i, (BSD_SchaeferU_Q i) ^ (e i).val) = _
              rw [map_prod]
              exact Finset.prod_congr rfl fun i _ =>
                map_pow (Units.coeHom _) _ _
          _ = (W0 : BSD_SchaeferL_Q) := hW.symm
      rw [pow_two, ← Units.val_mul]
      exact h1
    obtain ⟨yO, hyO⟩ : ∃ yO : BSD_SchaeferOL_Q,
        (yO : BSD_SchaeferL_Q) = (w : BSD_SchaeferL_Q) := by
      have hmem : (w : BSD_SchaeferL_Q) ^ 2
          ∈ integralClosure ℤ BSD_SchaeferL_Q := by
        rw [hwL]; exact W0.2
      obtain ⟨y, hy⟩ :=
        IsIntegrallyClosedIn.exists_algebraMap_eq_of_pow_mem_subalgebra
          (S := integralClosure ℤ BSD_SchaeferL_Q)
          (show 0 < 2 by norm_num) hmem
      exact ⟨y, hy⟩
    have hy2 : yO ^ 2 = W0 := by
      apply Subtype.ext
      show (yO : BSD_SchaeferL_Q) ^ 2 = (W0 : BSD_SchaeferL_Q)
      rw [hyO]; exact hwL
    have hyO0 : yO ≠ 0 := by
      intro h
      rw [h] at hyO
      exact Units.ne_zero w (by simpa using hyO.symm)
    have hUO0 : ∀ i, BSD_SchaeferUO_Q i ≠ 0 := by
      intro i hi
      have h0 : (BSD_SchaeferU_Q i : BSD_SchaeferL_Q) = 0 := by
        rw [← BSD_SchaeferUO_coe_Q i, hi]; rfl
      exact Units.ne_zero _ h0
    have hfactprod : ∀ (s : Finset (Fin 7))
        (J : Fin 7 → Ideal BSD_SchaeferOL_Q), (∀ i ∈ s, J i ≠ 0) →
        factorization (∏ i ∈ s, J i)
          = ∑ i ∈ s, factorization (J i) := by
      intro s J
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.prod_empty, Finset.sum_empty,
          factorization_one]
      | insert a s has ih =>
        intro hJ
        rw [Finset.prod_insert has, Finset.sum_insert has,
          factorization_mul
            (hJ a (Finset.mem_insert_self a s))
            (Finset.prod_ne_zero_iff.mpr fun i hi =>
              hJ i (Finset.mem_insert_of_mem hi)),
          ih (fun i hi => hJ i (Finset.mem_insert_of_mem hi))]
    have hfact : factorization (Ideal.span {yO ^ 2})
        = ∑ i, (e i).val • factorization
            (Ideal.span {BSD_SchaeferUO_Q i}) := by
      have h2 : Ideal.span {W0}
          = ∏ i, (Ideal.span {BSD_SchaeferUO_Q i}) ^ (e i).val := by
        rw [hW0def, ← Ideal.prod_span_singleton]
        exact Finset.prod_congr rfl fun i _ =>
          (Ideal.span_singleton_pow _ _).symm
      rw [hy2, h2, hfactprod _ _ (fun i _ => pow_ne_zero _
        (by simpa using hUO0 i))]
      exact Finset.sum_congr rfl fun i _ => factorization_pow
    have hfactL : factorization (Ideal.span {yO ^ 2})
        = 2 • factorization (Ideal.span {yO}) := by
      rw [← Ideal.span_singleton_pow]; exact factorization_pow
    have key' : ∀ {x y : BSD_SchaeferOL_Q}, x ∉ Ideal.span {y} →
        Ideal.span {x} ≠ Ideal.span {y} := by
      intro x y h hEq; exact h (hEq ▸ Ideal.mem_span_singleton_self x)
    have key'' : ∀ {x y : BSD_SchaeferOL_Q}, x ∉ Ideal.span {y} →
        Ideal.span {y} ≠ Ideal.span {x} := by
      intro x y h hEq; exact h (hEq.symm ▸ Ideal.mem_span_singleton_self x)
    have hnt : ∀ x : BSD_SchaeferOL_Q,
        factorization (Ideal.span {x})
          = Finsupp.single (Ideal.span {x}) 1 →
        Ideal.span {x} ≠ ⊤ := by
      intro x hfx h
      rw [h] at hfx
      have h3 : factorization (⊤ : Ideal BSD_SchaeferOL_Q) = 0 := by
        rw [← Ideal.one_eq_top]; exact factorization_one
      rw [h3] at hfx
      have h4 := Finsupp.ext_iff.mp hfx ⊤
      simp at h4
    have hnt2 : Ideal.span {BSD_SchaeferPi2O_Q} ≠ ⊤ :=
      hnt _ BSD_SchaeferFactorization_pi2O_Q
    have hnt11a : Ideal.span {BSD_SchaeferPi11aO_Q} ≠ ⊤ :=
      hnt _ BSD_SchaeferFactorization_pi11aO_Q
    have hnt11b : Ideal.span {BSD_SchaeferPi11bO_Q} ≠ ⊤ :=
      hnt _ BSD_SchaeferFactorization_pi11bO_Q
    have hnt13a : Ideal.span {BSD_SchaeferPi13aO_Q} ≠ ⊤ :=
      hnt _ BSD_SchaeferFactorization_pi13aO_Q
    have hnt13b : Ideal.span {BSD_SchaeferPi13bO_Q} ≠ ⊤ :=
      hnt _ BSD_SchaeferFactorization_pi13bO_Q
    have hEpsTop : Ideal.span {BSD_SchaeferEpsO_Q} = ⊤ :=
      Ideal.span_singleton_eq_top.mpr BSD_SchaeferEpsO_isUnit_Q
    have hne2 : Ideal.span {BSD_SchaeferPi2O_Q}
        ≠ Ideal.span {BSD_SchaeferEpsO_Q} :=
      fun h => hnt2 (h.trans hEpsTop)
    have hne11a : Ideal.span {BSD_SchaeferPi11aO_Q}
        ≠ Ideal.span {BSD_SchaeferEpsO_Q} :=
      fun h => hnt11a (h.trans hEpsTop)
    have hne11b : Ideal.span {BSD_SchaeferPi11bO_Q}
        ≠ Ideal.span {BSD_SchaeferEpsO_Q} :=
      fun h => hnt11b (h.trans hEpsTop)
    have hne13a : Ideal.span {BSD_SchaeferPi13aO_Q}
        ≠ Ideal.span {BSD_SchaeferEpsO_Q} :=
      fun h => hnt13a (h.trans hEpsTop)
    have hne13b : Ideal.span {BSD_SchaeferPi13bO_Q}
        ≠ Ideal.span {BSD_SchaeferEpsO_Q} :=
      fun h => hnt13b (h.trans hEpsTop)
    have hF0 : ∀ j : Fin 7, j ≠ 0 →
        factorization (Ideal.span {BSD_SchaeferUO_Q 0})
          (Ideal.span {BSD_SchaeferUO_Q j}) = 0 := by
      intro j _
      have h1 : Ideal.span {BSD_SchaeferUO_Q 0} = ⊤ := by
        simp [BSD_SchaeferUO_Q,
          Ideal.span_singleton_eq_top.mpr isUnit_one.neg]
      rw [h1, ← Ideal.one_eq_top, factorization_one]
      exact Finsupp.zero_apply
    have hFapp : ∀ i j : Fin 7, i ≠ j →
        factorization (Ideal.span {BSD_SchaeferUO_Q i})
          (Ideal.span {BSD_SchaeferUO_Q j}) = 0 := by
      intro i j hij
      by_cases hi0 : i = 0
      · subst hi0
        exact hF0 j (fun h => hij h.symm)
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd hij (by decide)
          | exact absurd (by decide) hi0
          | simp [BSD_SchaeferUO_Q,
              BSD_SchaeferFactorization_neg_one_Q,
              BSD_SchaeferFactorization_epsO_Q,
              BSD_SchaeferFactorization_pi2O_Q,
              BSD_SchaeferFactorization_pi11aO_Q,
              BSD_SchaeferFactorization_pi11bO_Q,
              BSD_SchaeferFactorization_pi13aO_Q,
              BSD_SchaeferFactorization_pi13bO_Q, hij,
              hnt2, hnt11a, hnt11b, hnt13a, hnt13b,
              hne2, hne11a, hne11b, hne13a, hne13b,
              key' BSD_SchaeferPi2O_not_mem_pi11aO_Q,
              key' BSD_SchaeferPi2O_not_mem_pi11bO_Q,
              key' BSD_SchaeferPi2O_not_mem_pi13aO_Q,
              key' BSD_SchaeferPi2O_not_mem_pi13bO_Q,
              key' BSD_SchaeferPi11aO_not_mem_pi11bO_Q,
              key'' BSD_SchaeferPi13aO_not_mem_pi11aO_Q,
              key'' BSD_SchaeferPi13bO_not_mem_pi11aO_Q,
              key'' BSD_SchaeferPi13aO_not_mem_pi11bO_Q,
              key'' BSD_SchaeferPi13bO_not_mem_pi11bO_Q,
              key'' BSD_SchaeferPi13bO_not_mem_pi13aO_Q]
    have hFdiag : ∀ j : Fin 7,
        j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 →
        factorization (Ideal.span {BSD_SchaeferUO_Q j})
          (Ideal.span {BSD_SchaeferUO_Q j}) = 1 := by
      intro j hj
      fin_cases j <;>
        first
          | exact absurd hj (by decide)
          | simp [BSD_SchaeferUO_Q, BSD_SchaeferFactorization_pi2O_Q,
              BSD_SchaeferFactorization_pi11aO_Q,
              BSD_SchaeferFactorization_pi11bO_Q,
              BSD_SchaeferFactorization_pi13aO_Q,
              BSD_SchaeferFactorization_pi13bO_Q]
    have hev : ∀ j : Fin 7,
        j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 → (e j).val = 0 := by
      intro j hj
      have h := Finsupp.ext_iff.mp (hfactL.symm.trans hfact)
        (Ideal.span {BSD_SchaeferUO_Q j})
      rw [Finsupp.smul_apply, smul_eq_mul, Finset.sum_apply']
        at h
      have hsum : (∑ i, ((e i).val
          • factorization (Ideal.span {BSD_SchaeferUO_Q i}))
            (Ideal.span {BSD_SchaeferUO_Q j}))
          = ((e j).val
            • factorization (Ideal.span {BSD_SchaeferUO_Q j}))
              (Ideal.span {BSD_SchaeferUO_Q j}) := by
        refine Finset.sum_eq_single j (fun i _ hij => ?_)
          (fun hi => absurd (Finset.mem_univ j) hi)
        simp [Finsupp.smul_apply, hFapp i j hij]
      have hsingle : ((e j).val
          • factorization (Ideal.span {BSD_SchaeferUO_Q j}))
            (Ideal.span {BSD_SchaeferUO_Q j}) = (e j).val := by
        rw [Finsupp.smul_apply, hFdiag j hj, smul_eq_mul, mul_one]
      rw [hsum, hsingle] at h
      have hlt : (e j).val < 2 := ZMod.val_lt (e j)
      omega
    have hdisj : ∀ i : Fin 7, i ∉ ({0, 1} : Finset (Fin 7)) →
        i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
      intro i hi
      fin_cases i <;> first | exact absurd hi (by decide) | decide
    have hneg1 : Algebra.norm ℤ (-1 : BSD_SchaeferOL_Q) = -1 := by
      have hfr : Module.finrank ℤ BSD_SchaeferOL_Q = 3 := by
        rw [NumberField.RingOfIntegers.rank]
        exact BSD_SchaeferL_finrank_Q
      have h1 : (-1 : BSD_SchaeferOL_Q)
          = algebraMap ℤ BSD_SchaeferOL_Q (-1) := by
        simp [algebraMap_int_eq]
      rw [h1, Algebra.norm_algebraMap, hfr]; norm_num
    have hN : ∀ i, Algebra.norm ℤ (BSD_SchaeferUO_Q i)
        = ![(-1), (-1), 2, (-11), 11, 13, (-169)] i := by
      intro i
      fin_cases i <;> simp [BSD_SchaeferUO_Q, hneg1,
        BSD_SchaeferEpsO_norm_Q, BSD_SchaeferPi2O_norm_Q,
        BSD_SchaeferPi11aO_norm_Q, BSD_SchaeferPi11bO_norm_Q,
        BSD_SchaeferPi13aO_norm_Q, BSD_SchaeferPi13bO_norm_Q]
    have hnorm : (Algebra.norm ℤ yO) ^ 2
        = (-1) ^ (e 0).val * (-1) ^ (e 1).val := by
      have h1 : (Algebra.norm ℤ yO) ^ 2 = ∏ i,
          (Algebra.norm ℤ (BSD_SchaeferUO_Q i)) ^ (e i).val := by
        have h2 : Algebra.norm ℤ (yO ^ 2) = ∏ i,
            Algebra.norm ℤ ((BSD_SchaeferUO_Q i) ^ (e i).val) := by
          rw [hy2, hW0def]; exact map_prod (Algebra.norm ℤ) _ _
        rw [map_pow] at h2
        simpa only [map_pow] using h2
      rw [h1, ← Finset.prod_subset (Finset.subset_univ {0, 1})
        (fun i _ hi => by rw [hev i (hdisj i hi), pow_zero]),
        Finset.prod_pair (show (0 : Fin 7) ≠ 1 by decide)]
      simp [hN]
    have hsq : (0 : ℤ) ≤ (Algebra.norm ℤ yO) ^ 2 := sq_nonneg _
    have ha0 : (e 0).val = 0 ∨ (e 0).val = 1 := by
      have h := ZMod.val_lt (e 0); omega
    have ha1 : (e 1).val = 0 ∨ (e 1).val = 1 := by
      have h := ZMod.val_lt (e 1); omega
    have h01 : ∀ a : ZMod 2, a.val = 0 → a = 0 := by decide
    rcases ha0 with ha0 | ha0 <;> rcases ha1 with ha1 | ha1
    · funext i
      by_cases hi : i = 0 ∨ i = 1
      · rcases hi with rfl | rfl
        · exact h01 _ ha0
        · exact h01 _ ha1
      · have hi' : i ∉ ({0, 1} : Finset (Fin 7)) := by
          simp [Finset.mem_insert, Finset.mem_singleton, hi]
        exact h01 _ (hev i (hdisj i hi'))
    · rw [ha0, ha1] at hnorm; simp at hnorm; omega
    · rw [ha0, ha1] at hnorm; simp at hnorm; omega
    · -- the remaining case: `yO ^ 2 = -ε`, impossible at `𝔭₁₃ₐ`
      have hW : W0 = -BSD_SchaeferEpsO_Q := by
        rw [hW0def, ← Finset.prod_subset (Finset.subset_univ {0, 1})
          (fun i _ hi => by rw [hev i (hdisj i hi), pow_zero]),
          Finset.prod_pair (show (0 : Fin 7) ≠ 1 by decide)]
        simp [BSD_SchaeferUO_Q, ha0, ha1]
      have hy2' : yO ^ 2 = -BSD_SchaeferEpsO_Q := by rw [hy2, hW]
      haveI : (Ideal.span {BSD_SchaeferPi13aO_Q}).IsPrime :=
        BSD_SchaeferPi13aO_prime_Q
      have hεmem := BSD_SchaeferEps_sub_eleven_mem_Q _
        BSD_SchaeferPi13aO_absNorm_Q
      haveI : Finite (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) :=
        (Nat.card_pos_iff.mp (by
          rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
            BSD_SchaeferPi13aO_absNorm_Q]; norm_num)).2
      haveI : Fintype (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) := Fintype.ofFinite _
      have hcard : Fintype.card (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) = 13 := by
        rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply,
          ← Ideal.absNorm_apply, BSD_SchaeferPi13aO_absNorm_Q]
      haveI : Fact (Nat.Prime 13) := ⟨BSD_SchaeferPrime_thirteen_Q⟩
      haveI : CharP (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) 13 :=
        charP_of_card_eq_prime hcard
      let e13 : ZMod 13 ≃+* (BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) :=
        ZMod.ringEquiv _ hcard
      have hmkε : Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13aO_Q})
          BSD_SchaeferEpsO_Q
          = (11 : BSD_SchaeferOL_Q
            ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) := by
        have h0 : Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13aO_Q})
            (BSD_SchaeferEpsO_Q - 11) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hεmem
        rw [map_sub, map_ofNat] at h0
        exact sub_eq_zero.mp h0
      have hmk : (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13aO_Q})
          yO) ^ 2 = -(11 : BSD_SchaeferOL_Q
            ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) := by
        have h3 : (Ideal.Quotient.mk
              (Ideal.span {BSD_SchaeferPi13aO_Q})) (yO ^ 2)
            = (Ideal.Quotient.mk
              (Ideal.span {BSD_SchaeferPi13aO_Q}))
              (-BSD_SchaeferEpsO_Q) := by
          rw [hy2']
        rw [map_pow, map_neg, hmkε] at h3
        exact h3
      have hz : (e13.symm (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13aO_Q}) yO)) ^ 2 = 2 := by
        rw [← map_pow, hmk, map_neg]
        have h11 : e13 (11 : ZMod 13)
            = (11 : BSD_SchaeferOL_Q
              ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) := map_ofNat e13 11
        rw [← h11, RingEquiv.symm_apply_apply]
        exact of_decide_eq_true rfl
      exact ((by exact of_decide_eq_true rfl :
        ∀ w : ZMod 13, w ^ 2 ≠ 2) _ hz).elim
  intro e f h
  have h2 : BSD_SchaeferCoordHom_Q (e - f) = 0 := by
    rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (key _ h2)

/-- **The coordinate isomorphism** of the span with
    `(Fin 7 → ZMod 2)`. -/
noncomputable def BSD_SchaeferCoordEquiv_Q :
    (Fin 7 → ZMod 2) ≃+ BSD_SchaeferSpan_Q :=
  AddMonoidHom.ofInjective BSD_SchaeferCoordHom_injective_Q

end Towers.BSD
