import Mathlib.RingTheory.Norm.Transitivity
import Towers.BSD.BSD_SchaeferContNorm
import Towers.BSD.BSD_SchaeferKummerFix

open Polynomial TensorProduct

attribute [local instance]
  Algebra.TensorProduct.rightAlgebra

namespace Towers.BSD

/-!
# C1-3: Φ_cont and δ_alg (Route C1, R2 form)

Φ_cont is the unique preimage of (T1)(class) lying in
ker(N) (R2 ruling): for a continuous class, the
strengthened assembly (R2(ii)) supplies a preimage with
NormSq = 1, and R2(i) (ker δ_Fix ∩ ker(N) = {1}) makes
it unique. δ_alg is the coordinate descent class of
4x(P) − θ, with the point at infinity sent to 1.
Compatibility Φ_cont ∘ kummerClassGlobal = δ_alg is
NOT in this brick; it is stated owed and closes at
C1-3b (the sign identity).

## Honesty lines

Model-internal, continuous part, global classes only.
B-I1 OPEN, standard-form identification owed.
(KLG)/(GEN₂) OPEN both directions; bypassed.
ker δ_Fix contains [−11]; uniqueness only inside
ker(N), R2(i) form exact.
Pricing variance recorded: AdjoinRoot norm API absent
at pin, point addition API absent; both API-shaped,
corrected bottom-up.
Missing arrows: 1, Φ-kernel inclusion at B-L4.
Φ_cont definition closes at this brick (C1-3);
compatibility closes at C1-3b. Neither claimed early.
Φ_cont surjective onto ker(N): NOT claimed.
No finiteness / Sel² = 0 / Ш[2] = 0 claim.
-/

-- ============================================================
-- §1. (T1) factors through the class; zero and add laws
-- ============================================================

/-- The included extracted cocycle of `f`, evaluated at
    `σ ∈ Fix`, is the sign element of `f.1 σ.1` — and a
    coboundary's values on Fix vanish, since Fix fixes
    every E[2] point. Hence (T1) factors through the
    H¹ class of `f`. -/
theorem BSD_T1_eq_of_mk_eq_Q (f g : BSD_cocycleSubgroupE2_Q)
    (h : QuotientAddGroup.mk'
      (AddMonoidHom.range BSD_coboundaryE2_Q) f
      = QuotientAddGroup.mk'
        (AddMonoidHom.range BSD_coboundaryE2_Q) g) :
    BSD_T1_Q f = BSD_T1_Q g := by
  have hsub : f - g ∈ AddMonoidHom.range BSD_coboundaryE2_Q :=
    QuotientAddGroup.eq_iff_sub_mem.mp h
  obtain ⟨b, hb⟩ := hsub
  have hval : ∀ σ : BSD_FixSubgroup_Q, f.1 σ.1 = g.1 σ.1 := by
    intro σ
    have h1 : (f - g).1 σ.1 = BSD_galoisActionE2_Q σ.1 b - b := by
      have h2 : (BSD_coboundaryE2_Q b).1 σ.1
          = BSD_galoisActionE2_Q σ.1 b - b := rfl
      rw [hb] at h2
      exact h2
    have h2 : (f - g).1 σ.1 = f.1 σ.1 - g.1 σ.1 := rfl
    rw [h2] at h1
    have hfix : BSD_galoisActionE2_Q σ.1 b = b := σ.2 b
    rw [hfix, sub_self] at h1
    exact sub_eq_zero.mp h1
  apply congrArg BSD_H1Mu2Fix_mk'_Q
  apply Subtype.ext
  funext σ
  show BSD_signMu2_Q (f.1 σ.1) = BSD_signMu2_Q (g.1 σ.1)
  rw [hval σ]

/-- (T1) of the zero cocycle is 1. -/
theorem BSD_T1_zero_Q : BSD_T1_Q 0 = 1 := by
  apply congrArg BSD_H1Mu2Fix_mk'_Q
  apply Subtype.ext
  funext σ
  show BSD_signMu2_Q (0 : BSD_E2_Q) = 1
  exact BSD_signMu2_one_Q

/-- (T1) is multiplicative in the cocycle. -/
theorem BSD_T1_add_Q (f g : BSD_cocycleSubgroupE2_Q) :
    BSD_T1_Q (f + g) = BSD_T1_Q f * BSD_T1_Q g := by
  rw [BSD_T1_Q, BSD_T1_Q, BSD_T1_Q, ← map_mul]
  apply congrArg BSD_H1Mu2Fix_mk'_Q
  apply Subtype.ext
  funext σ
  show BSD_signMu2_Q (f.1 σ.1 + g.1 σ.1)
    = BSD_signMu2_Q (f.1 σ.1) * BSD_signMu2_Q (g.1 σ.1)
  exact BSD_signMu2_mul_Q _ _

-- ============================================================
-- §2. Φ_cont: the unique ker(N) preimage
-- ============================================================

/-- The square-class projection is multiplicative. -/
theorem BSD_classOf_mul_Q (u v : BSD_SchaeferL_Qˣ) :
    BSD_SchaeferClassOf_Q (u * v)
      = BSD_SchaeferClassOf_Q u * BSD_SchaeferClassOf_Q v := by
  show QuotientGroup.mk' _ (u * v)
    = QuotientGroup.mk' _ u * QuotientGroup.mk' _ v
  exact map_mul _ _ _

/-- The square-class projection of an inverse. -/
theorem BSD_classOf_inv_Q (u : BSD_SchaeferL_Qˣ) :
    BSD_SchaeferClassOf_Q u⁻¹
      = (BSD_SchaeferClassOf_Q u)⁻¹ := by
  show QuotientGroup.mk' _ u⁻¹ = (QuotientGroup.mk' _ u)⁻¹
  exact map_inv _ _

/-- The square-class projection of 1 is 1. -/
theorem BSD_classOf_one_Q :
    BSD_SchaeferClassOf_Q 1 = 1 := by
  show QuotientGroup.mk' _ (1 : BSD_SchaeferL_Qˣ) = 1
  exact map_one _

/-- A chosen continuous representative of a continuous
    class. -/
noncomputable def BSD_PhiContRep_Q (c : BSD_H1_contQ) :
    BSD_cocycleSubgroupContE2_Q :=
  ⟨Classical.choose (BSD_mem_H1_contQ.mp c.2),
    (Classical.choose_spec (BSD_mem_H1_contQ.mp c.2)).1⟩

theorem BSD_PhiContRep_spec_Q (c : BSD_H1_contQ) :
    QuotientAddGroup.mk'
      (AddMonoidHom.range BSD_coboundaryE2_Q)
      (BSD_PhiContRep_Q c).1 = c.1 :=
  (Classical.choose_spec (BSD_mem_H1_contQ.mp c.2)).2

/-- A chosen assembly unit for the representative: its
    δ_Fix-class is (T1) of the representative and its
    descended norm is 1 (R2(ii)). -/
noncomputable def BSD_PhiContUnit_Q (c : BSD_H1_contQ) :
    BSD_SchaeferL_Qˣ :=
  Classical.choose (BSD_assembly_cont_norm_Q
    (BSD_PhiContRep_Q c))

theorem BSD_PhiContUnit_spec_Q (c : BSD_H1_contQ) :
    BSD_kummerDeltaFix_Q
        (BSD_SchaeferClassOf_Q (BSD_PhiContUnit_Q c))
      = BSD_T1_Q (BSD_PhiContRep_Q c).1
    ∧ BSD_SchaeferNormSq_Q
        (BSD_SchaeferClassOf_Q (BSD_PhiContUnit_Q c)) = 1 :=
  Classical.choose_spec (BSD_assembly_cont_norm_Q
    (BSD_PhiContRep_Q c))

/-- The value of Φ_cont at a class: the square class of
    the chosen assembly unit. Well-defined by the master
    lemma below. -/
noncomputable def BSD_PhiContVal_Q (c : BSD_H1_contQ) :
    BSD_SchaeferSqClasses_Q :=
  BSD_SchaeferClassOf_Q (BSD_PhiContUnit_Q c)

/-- **Master well-definedness**: any assembly unit for
    any continuous representative of `c` has square
    class `Φ_cont c`. Two such units differ by an
    element of ker δ_Fix ∩ ker(N), which is {1} by
    R2(i); the (T1)-values agree by §1. -/
theorem BSD_PhiContVal_eq_of_spec_Q (c : BSD_H1_contQ)
    (f : BSD_cocycleSubgroupContE2_Q)
    (hf : QuotientAddGroup.mk'
      (AddMonoidHom.range BSD_coboundaryE2_Q) f.1 = c.1)
    (a : BSD_SchaeferL_Qˣ)
    (hδ : BSD_kummerDeltaFix_Q (BSD_SchaeferClassOf_Q a)
      = BSD_T1_Q f.1)
    (hN : BSD_SchaeferNormSq_Q (BSD_SchaeferClassOf_Q a)
      = 1) :
    BSD_PhiContVal_Q c = BSD_SchaeferClassOf_Q a := by
  obtain ⟨hδ₀, hN₀⟩ := BSD_PhiContUnit_spec_Q c
  have hT1 : BSD_T1_Q (BSD_PhiContRep_Q c).1 = BSD_T1_Q f.1 :=
    BSD_T1_eq_of_mk_eq_Q _ _
      (by rw [BSD_PhiContRep_spec_Q, hf])
  have hδ' : BSD_kummerDeltaFix_Q
      (BSD_SchaeferClassOf_Q (BSD_PhiContUnit_Q c * a⁻¹)) = 1 := by
    rw [BSD_classOf_mul_Q, BSD_classOf_inv_Q, map_mul,
      map_inv, hδ₀, hT1, hδ, mul_inv_cancel]
  have hN' : BSD_SchaeferNormSq_Q
      (BSD_SchaeferClassOf_Q (BSD_PhiContUnit_Q c * a⁻¹)) = 1 := by
    rw [BSD_classOf_mul_Q, BSD_classOf_inv_Q, map_mul,
      map_inv, hN₀, hN, mul_inv_cancel]
  have hker := BSD_ker_deltaFix_inter_kerN_Q
    (BSD_PhiContUnit_Q c * a⁻¹) hδ' hN'
  show BSD_SchaeferClassOf_Q (BSD_PhiContUnit_Q c)
    = BSD_SchaeferClassOf_Q a
  apply QuotientGroup.eq.mpr
  have hmem : (BSD_PhiContUnit_Q c)⁻¹ * a
      ∈ BSD_SchaeferSqSub_Q := by
    have h1 : (BSD_PhiContUnit_Q c)⁻¹ * a
        = (BSD_PhiContUnit_Q c * a⁻¹)⁻¹ := by
      rw [mul_inv_rev, inv_inv, mul_comm]
    rw [h1]
    exact inv_mem ((QuotientGroup.eq_one_iff _).mp hker)
  exact hmem

/-- **Φ_cont**: the continuous comparison map, as a
    bundled hom from H¹_cont to the Additive-wrapped
    square classes. Its value at a class is the unique
    ker(N) preimage of (T1)(class). -/
noncomputable def BSD_PhiCont_Q :
    BSD_H1_contQ →+ Additive BSD_SchaeferSqClasses_Q where
  toFun := fun c => Additive.ofMul (BSD_PhiContVal_Q c)
  map_zero' := by
    show Additive.ofMul (BSD_PhiContVal_Q 0) = 0
    have hf0 : QuotientAddGroup.mk'
        (AddMonoidHom.range BSD_coboundaryE2_Q)
        ((⟨0, BSD_cocycleSubgroupContE2_Q.zero_mem⟩ :
          BSD_cocycleSubgroupContE2_Q).1) = (0 : BSD_H1_contQ).1 := by
      show QuotientAddGroup.mk'
          (AddMonoidHom.range BSD_coboundaryE2_Q)
          (0 : BSD_cocycleSubgroupE2_Q) = 0
      exact map_zero _
    have h := BSD_PhiContVal_eq_of_spec_Q 0
      ⟨0, BSD_cocycleSubgroupContE2_Q.zero_mem⟩ hf0
      1 (by rw [BSD_classOf_one_Q, map_one, BSD_T1_zero_Q])
      (by rw [BSD_classOf_one_Q, map_one])
    rw [h, BSD_classOf_one_Q]
    rfl
  map_add' := by
    intro c d
    show Additive.ofMul (BSD_PhiContVal_Q (c + d))
      = Additive.ofMul (BSD_PhiContVal_Q c)
        + Additive.ofMul (BSD_PhiContVal_Q d)
    have hrep : QuotientAddGroup.mk'
        (AddMonoidHom.range BSD_coboundaryE2_Q)
        ((BSD_PhiContRep_Q c + BSD_PhiContRep_Q d :
          BSD_cocycleSubgroupContE2_Q).1) = (c + d).1 := by
      have h1 : (BSD_PhiContRep_Q c + BSD_PhiContRep_Q d :
          BSD_cocycleSubgroupContE2_Q).1
          = (BSD_PhiContRep_Q c).1 + (BSD_PhiContRep_Q d).1 := rfl
      rw [h1, map_add, BSD_PhiContRep_spec_Q,
        BSD_PhiContRep_spec_Q, AddSubgroup.coe_add]
      rfl
    have h := BSD_PhiContVal_eq_of_spec_Q (c + d)
      (BSD_PhiContRep_Q c + BSD_PhiContRep_Q d) hrep
      (BSD_PhiContUnit_Q c * BSD_PhiContUnit_Q d)
      (by rw [BSD_classOf_mul_Q, map_mul,
        (BSD_PhiContUnit_spec_Q c).1,
        (BSD_PhiContUnit_spec_Q d).1,
        AddSubgroup.coe_add, BSD_T1_add_Q])
      (by rw [BSD_classOf_mul_Q, map_mul,
        (BSD_PhiContUnit_spec_Q c).2,
        (BSD_PhiContUnit_spec_Q d).2, mul_one])
    rw [h, BSD_classOf_mul_Q]
    rfl

/-- Φ_cont, applied: the underlying square class is the
    chosen assembly unit's class. -/
theorem BSD_PhiCont_apply_Q (c : BSD_H1_contQ) :
    Additive.toMul (BSD_PhiCont_Q c) = BSD_PhiContVal_Q c :=
  rfl

/-- **ker(N) landing**: Φ_cont lands in ker(N), by
    construction (the assembly unit's NormSq is 1). -/
theorem BSD_PhiCont_mem_kerN_Q (c : BSD_H1_contQ) :
    BSD_PhiCont_Q c ∈ BSD_SchaeferKerN_Q := by
  rw [BSD_SchaeferMemKerN_Q, BSD_PhiCont_apply_Q]
  exact (BSD_PhiContUnit_spec_Q c).2

-- ============================================================
-- §3. δ_alg: the coordinate descent class
-- ============================================================

/-- The descent element `algebraMap q − θ` is nonzero
    for every rational `q`: θ is not rational, since
    `f(q) ≠ 0` (no rational root) while `f(θ) = 0`,
    read through the chosen embedding. -/
theorem BSD_descentElt_ne_zero_Q (q : ℚ) :
    BSD_SchaeferDescentElt_Q q ≠ 0 := by
  intro h
  have h2 : BSD_schaeferEmb0_Q (BSD_SchaeferDescentElt_Q q)
      = 0 := by rw [h, map_zero]
  rw [BSD_SchaeferDescentElt_Q, map_sub, AlgHom.commutes,
    BSD_schaeferEmb0_theta_Q] at h2
  have heq : algebraMap ℚ BSD_KbarQ q
      = BSD_schaeferRoot0_Q := sub_eq_zero.mp h2
  have hroot : Polynomial.aeval (algebraMap ℚ BSD_KbarQ q)
      BSD_SchaeferCubic_Q = 0 := by
    rw [heq]
    exact BSD_schaeferRoot0_spec_Q
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    at hroot
  have hne := BSD_SchaeferCubic_no_root_Q q
  exact hne ((algebraMap ℚ BSD_KbarQ).injective
    (by rw [hroot, map_zero]))

open Classical in
/-- The descent unit of a global Kummer-domain point:
    the unit of `4x(P) − θ` for an affine point, and `1`
    at the point at infinity. -/
noncomputable def BSD_deltaAlgUnit_Q
    (P : BSD_kummerDomain_Q ⊤) : BSD_SchaeferL_Qˣ :=
  if P = 0 then 1
  else Units.mk0
    (BSD_SchaeferDescentElt_Q (4 * BSD_pointXrat_Q P))
    (BSD_descentElt_ne_zero_Q _)

/-- **δ_alg**: the coordinate descent map, as a plain
    function to the Additive-wrapped square classes. -/
noncomputable def BSD_deltaAlg_Q
    (P : BSD_kummerDomain_Q ⊤) :
    Additive BSD_SchaeferSqClasses_Q :=
  Additive.ofMul (BSD_SchaeferClassOf_Q
    (BSD_deltaAlgUnit_Q P))

/-- δ_alg at the point at infinity is zero. -/
theorem BSD_deltaAlg_zero_Q : BSD_deltaAlg_Q 0 = 0 := by
  show Additive.ofMul (BSD_SchaeferClassOf_Q
    (BSD_deltaAlgUnit_Q 0)) = 0
  rw [BSD_deltaAlgUnit_Q, if_pos rfl, BSD_classOf_one_Q]
  rfl

/-- The point equation in rational coordinates: for an
    affine global point, `f(4x) = 16(2y + 1)²`. -/
theorem BSD_eval_descent_Q (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) :
    BSD_SchaeferCubic_Q.eval (4 * BSD_pointXrat_Q P)
      = 16 * (2 * BSD_pointYrat_Q P + 1) ^ 2 := by
  have hP1 : P.1 ≠ 0 := fun hh => hP (Subtype.ext hh)
  obtain ⟨x, y, hns, hPt⟩ : ∃ x y, ∃ h :
      WeierstrassCurve.Affine.Nonsingular
        (BSD_E143.baseChange BSD_KbarQ) x y,
      P.1 = WeierstrassCurve.Affine.Point.some x y h := by
    cases hPt : P.1 with
    | zero => exact absurd hPt hP1
    | some x y hh => exact ⟨x, y, hh, rfl⟩
  have hx : algebraMap ℚ BSD_KbarQ (BSD_pointXrat_Q P) = x := by
    rw [BSD_pointXrat_spec_Q, hPt]
    rfl
  have hy : algebraMap ℚ BSD_KbarQ (BSD_pointYrat_Q P) = y := by
    rw [BSD_pointYrat_spec_Q, hPt]
    rfl
  have heq : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2 := by
    have h1 := (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
    simp only [WeierstrassCurve.baseChange,
      WeierstrassCurve.map, BSD_E143] at h1
    norm_num at h1
    linear_combination h1
  apply (algebraMap ℚ BSD_KbarQ).injective
  rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  have ht : algebraMap ℚ BSD_KbarQ (4 * BSD_pointXrat_Q P)
      = 4 * x := by
    rw [map_mul, hx]
    norm_num
  have h2 : Polynomial.aeval (algebraMap ℚ BSD_KbarQ
      (4 * BSD_pointXrat_Q P)) BSD_SchaeferCubic_Q
      = (4 * x) ^ 3 - 4 * (4 * x) ^ 2 - 16 * (4 * x)
        - 112 := by
    have hfm : BSD_SchaeferCubic_Q.map (algebraMap ℚ BSD_KbarQ)
        = X ^ 3 - 4 * X ^ 2 - 16 * X - 112 := by
      simp [BSD_SchaeferCubic_Q]
    rw [ht, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      hfm]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
  have hRHS : algebraMap ℚ BSD_KbarQ
      (16 * (2 * BSD_pointYrat_Q P + 1) ^ 2)
      = 16 * (2 * y + 1) ^ 2 := by
    simp only [map_mul, map_pow, map_add, map_one, map_ofNat,
      hy]
  rw [h2, hRHS]
  linear_combination -64 * heq

/-- The norm of the descent element is the square
    `16(2y + 1)²` in ℚ, for an affine global point:
    the norm is `f(4x)` by the embeddings product. -/
theorem BSD_norm_descentElt_Q (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) :
    Algebra.norm ℚ (BSD_SchaeferDescentElt_Q
      (4 * BSD_pointXrat_Q P))
      = 16 * (2 * BSD_pointYrat_Q P + 1) ^ 2 := by
  have hprod : algebraMap ℚ BSD_KbarQ
      (Algebra.norm ℚ (BSD_SchaeferDescentElt_Q
        (4 * BSD_pointXrat_Q P)))
      = ∏ r : BSD_SchaeferRootSet_Q,
        (algebraMap ℚ BSD_KbarQ (4 * BSD_pointXrat_Q P)
          - r.1) := by
    letI := minpoly.AlgHom.fintype ℚ BSD_SchaeferL_Q
      BSD_KbarQ
    have hpoint : ∀ σ : BSD_SchaeferL_Q →ₐ[ℚ] BSD_KbarQ,
        σ (BSD_SchaeferDescentElt_Q (4 * BSD_pointXrat_Q P))
          = algebraMap ℚ BSD_KbarQ (4 * BSD_pointXrat_Q P)
            - (BSD_schaeferEmbEquivRoots_Q σ).1 := by
      intro σ
      rw [BSD_SchaeferDescentElt_Q, map_sub, AlgHom.commutes]
      rfl
    rw [Algebra.norm_eq_prod_embeddings,
      Finset.prod_congr rfl (fun σ _ => hpoint σ)]
    exact Equiv.prod_comp BSD_schaeferEmbEquivRoots_Q
      (fun r => algebraMap ℚ BSD_KbarQ
        (4 * BSD_pointXrat_Q P) - r.1)
  have hprod2 : ∏ r : BSD_SchaeferRootSet_Q,
      (algebraMap ℚ BSD_KbarQ (4 * BSD_pointXrat_Q P) - r.1)
      = algebraMap ℚ BSD_KbarQ
        (BSD_SchaeferCubic_Q.eval (4 * BSD_pointXrat_Q P)) := by
    classical
    rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
      Polynomial.Splits.aeval_eq_prod_aroots_of_monic
        (IsAlgClosed.splits _) BSD_SchaeferCubic_monic_Q]
    show ∏ r : ↥((BSD_SchaeferCubic_Q.aroots
        BSD_KbarQ).toFinset),
        (algebraMap ℚ BSD_KbarQ (4 * BSD_pointXrat_Q P) - r.1)
      = _
    rw [Finset.prod_coe_sort]
    show (BSD_SchaeferCubic_Q.aroots BSD_KbarQ).toFinset.prod
        (fun z => algebraMap ℚ BSD_KbarQ
          (4 * BSD_pointXrat_Q P) - z) = _
    rw [Finset.prod, Multiset.toFinset_val,
      ((Polynomial.nodup_aroots_iff_of_splits
        BSD_SchaeferCubic_monic_Q.ne_zero
        (IsAlgClosed.splits _)).mpr
        BSD_SchaeferCubic_irreducible_Q.separable).dedup]
  apply (algebraMap ℚ BSD_KbarQ).injective
  rw [hprod, hprod2, BSD_eval_descent_Q P hP]

/-- **δ_alg lands in ker(N)**: its descended norm is a
    square in ℚˣ (the norm computation above; at the
    point at infinity the class is 1). -/
theorem BSD_deltaAlg_normSq_Q (P : BSD_kummerDomain_Q ⊤) :
    BSD_SchaeferNormSq_Q (BSD_SchaeferClassOf_Q
      (BSD_deltaAlgUnit_Q P)) = 1 := by
  by_cases hP : P = 0
  · subst hP
    rw [BSD_deltaAlgUnit_Q, if_pos rfl, BSD_classOf_one_Q,
      map_one]
  · have hunit : BSD_deltaAlgUnit_Q P
        = Units.mk0 (BSD_SchaeferDescentElt_Q
            (4 * BSD_pointXrat_Q P))
          (BSD_descentElt_ne_zero_Q _) := by
      rw [BSD_deltaAlgUnit_Q, if_neg hP]
    rw [hunit, BSD_SchaeferNormSq_mk_Q,
      QuotientGroup.eq_one_iff, BSD_SchaeferSqSubRat_mem_Q]
    refine ⟨Units.mk0 (4 * (2 * BSD_pointYrat_Q P + 1))
      (by
        have hne : (2 : ℚ) * BSD_pointYrat_Q P + 1 ≠ 0 := by
          intro hh
          have h2 : BSD_SchaeferCubic_Q.eval
              (4 * BSD_pointXrat_Q P) = 0 := by
            rw [BSD_eval_descent_Q P hP, hh]
            norm_num
          exact BSD_SchaeferCubic_no_root_Q _ h2
        exact mul_ne_zero (by norm_num) hne), ?_⟩
    apply Units.ext
    show (4 * (2 * BSD_pointYrat_Q P + 1))
        * (4 * (2 * BSD_pointYrat_Q P + 1))
      = Algebra.norm ℚ (BSD_SchaeferDescentElt_Q
          (4 * BSD_pointXrat_Q P))
    rw [BSD_norm_descentElt_Q P hP]
    ring

/-- δ_alg, as a wrapped class, lies in ker(N). -/
theorem BSD_deltaAlg_mem_kerN_Q (P : BSD_kummerDomain_Q ⊤) :
    BSD_deltaAlg_Q P ∈ BSD_SchaeferKerN_Q := by
  rw [BSD_SchaeferMemKerN_Q]
  show BSD_SchaeferNormSq_Q (BSD_SchaeferClassOf_Q
    (BSD_deltaAlgUnit_Q P)) = 1
  exact BSD_deltaAlg_normSq_Q P

end Towers.BSD
