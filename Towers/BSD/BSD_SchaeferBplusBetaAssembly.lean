import Towers.BSD.BSD_SchaeferBplusBetaSignTransport
import Towers.BSD.BSD_SchaeferACoreCriteria
import Towers.BSD.BSD_SchaeferACoreSigned
import Towers.BSD.BSD_SchaeferSUnitPrimes
import Towers.BSD.BSD_SchaeferBplusLambdaAdd
import Towers.BSD.BSD_SchaeferLiftQuad

/-!
# (d) BUILD, headline completion — `BSD_SchaeferBplusBetaAssembly`

The assembly (C) of DESIGN-D3-RECORD-2026-12-26 §4, producing
(d)'s headline (A-SIGNED-β) in the SUnitGen-carrying consumer
form γ-red (re-route d698555) expects:

  ∀ (hS : BSD_SchaeferSUnitGen_Q) (c : BSD_H1_contQ)
    (hc : ∀ 𝔮, c ∈ BSD_localCondCont_Q (BSD_decompGroup_Q 𝔮.1)),
    BSD_LambdaStarPin_Q (Additive.toMul (BSD_comparison_Q c)) = 0.

Route: per place 𝔮, `BSD_resSq_Q 𝔮 (toMul (Φ c))` via A2's
cocycle-sign criterion (`BSD_splitsAt_iff_cocycleSign_Q`),
the (SQ-δ) signed-square decomposition with NormSq tracking
(`BSD_signedSquare_normSq_Q`), the csign algebra of Part 1,
and the pair-determination of Part 2 (the (A2)-form of the
criteria: the RelD sign of a class is a function of its
`(δ_{Fix⊓D(𝔮)}, NormSq)` pair, by (K) applied to the ratio).
-/

namespace Towers.BSD

/-- **Csign of a diagonal unit is `1`**: the cocycle unit of
    `diagUnit a` is trivial, since the Galois action fixes
    the diagonal. -/
theorem BSD_cocycleSign_diagUnit_Q (a : BSD_SchaeferL_Qˣ)
    (σ : BSD_galoisGroup_Q) (r : BSD_SchaeferRootSet_Q) :
    BSD_cocycleSign_Q (BSD_diagUnit_Q a) σ r = 1 := by
  unfold BSD_cocycleSign_Q
  rw [BSD_tensorActUnits_diagUnit_Q, mul_inv_cancel]
  simp

/-- **Csign is multiplicative in the root**: the cocycle
    unit of a product of roots is the product of the cocycle
    units, and `splitHom` is a homomorphism. -/
theorem BSD_cocycleSign_mul_Q (β₁ β₂ : BSD_SchaeferTensor_Qˣ)
    (σ : BSD_galoisGroup_Q) (r : BSD_SchaeferRootSet_Q) :
    BSD_cocycleSign_Q (β₁ * β₂) σ r
      = BSD_cocycleSign_Q β₁ σ r
        * BSD_cocycleSign_Q β₂ σ r := by
  have hcu : BSD_tensorActUnits_Q σ (β₁ * β₂) * (β₁ * β₂)⁻¹
      = (BSD_tensorActUnits_Q σ β₁ * β₁⁻¹)
        * (BSD_tensorActUnits_Q σ β₂ * β₂⁻¹) := by
    rw [map_mul, mul_inv_rev, mul_comm (β₂⁻¹) (β₁⁻¹),
      mul_mul_mul_comm]
  unfold BSD_cocycleSign_Q
  rw [hcu, Units.val_mul, map_mul, Pi.mul_apply]

/-- **Csign of an inverse root is the inverse sign**: the
    cocycle unit of `β⁻¹` is the inverse of the cocycle unit
    of `β` (the tensor algebra is commutative), and the
    `splitHom` values of inverse units multiply to `1`. -/
theorem BSD_cocycleSign_inv_Q (β : BSD_SchaeferTensor_Qˣ)
    (σ : BSD_galoisGroup_Q) (r : BSD_SchaeferRootSet_Q) :
    BSD_cocycleSign_Q β⁻¹ σ r
      = (BSD_cocycleSign_Q β σ r)⁻¹ := by
  have hcu : BSD_tensorActUnits_Q σ β⁻¹ * (β⁻¹)⁻¹
      = (BSD_tensorActUnits_Q σ β * β⁻¹)⁻¹ := by
    rw [map_inv, mul_inv_rev, inv_inv]
    exact mul_comm _ _
  have key : BSD_splitHom_Q
        (↑((BSD_tensorActUnits_Q σ β * β⁻¹)⁻¹) :
          BSD_SchaeferTensor_Q) r
      * BSD_splitHom_Q
        (↑(BSD_tensorActUnits_Q σ β * β⁻¹) :
          BSD_SchaeferTensor_Q) r = 1 := by
    rw [← Pi.mul_apply, ← map_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, map_one, Pi.one_apply]
  unfold BSD_cocycleSign_Q
  rw [hcu]
  exact eq_inv_of_mul_eq_one_left key

/-- The diagonal unit of an inverse is the inverse diagonal
    unit (uniqueness of inverses in the image of the field
    `L`). -/
theorem BSD_diagUnit_inv_Q (a : BSD_SchaeferL_Qˣ) :
    (BSD_diagUnit_Q a)⁻¹ = BSD_diagUnit_Q a⁻¹ := by
  have h : BSD_diagUnit_Q a⁻¹ * BSD_diagUnit_Q a = 1 := by
    rw [← BSD_diagUnit_mul_Q, inv_mul_cancel,
      BSD_diagUnit_one_Q]
  exact (eq_inv_of_mul_eq_one_left h).symm

/-- **Pair-determination of the RelD sign (the (A2)-form of
    the criteria)**: if two classes have the same
    `(δ_{Fix⊓D(𝔮)}, NormSq)` pair, then their cocycle signs
    at every `σ ∈ RelD(𝔮)` agree, for arbitrary choices of
    roots.  The ratio class has pair `(1, 1)`, so (K) makes
    it split at `𝔮`, and A2's criterion reads the sign of
    the ratio root — a product of the two roots, adjusted by
    a diagonal unit — as `1`. -/
theorem BSD_cocycleSign_eq_of_pair_eq_Q (𝔮 : BSD_PlaceQ)
    (x y : BSD_SchaeferSqClasses_Q)
    (βx βy : BSD_SchaeferTensor_Qˣ)
    (hβx : βx ^ 2 = BSD_diagUnit_Q (BSD_classRep_Q x))
    (hβy : βy ^ 2 = BSD_diagUnit_Q (BSD_classRep_Q y))
    (hδ : BSD_kummerDeltaOf_Q
        (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1) x
      = BSD_kummerDeltaOf_Q
        (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1) y)
    (hN : BSD_SchaeferNormSq_Q x = BSD_SchaeferNormSq_Q y)
    (σ : BSD_galoisGroup_Q)
    (hσ : σ ∈ BSD_decompGroupRel_Q 𝔮 BSD_Lfield_Q) :
    BSD_cocycleSign_Q βx σ BSD_root0OfEmb_Q
      = BSD_cocycleSign_Q βy σ BSD_root0OfEmb_Q := by
  classical
  -- the representative of the inverse class, up to a square
  have hrep : BSD_SchaeferClassOf_Q (BSD_classRep_Q (y⁻¹))
      = BSD_SchaeferClassOf_Q ((BSD_classRep_Q y)⁻¹) := by
    rw [BSD_classOf_classRep_Q, BSD_classOf_invA_Q,
      BSD_classOf_classRep_Q]
  obtain ⟨s, hs⟩ := (BSD_SchaeferSqSub_mem_Q _).mp
    ((QuotientGroup.eq).mp hrep)
  -- hs : s * s = (rep y⁻¹)⁻¹ * (rep y)⁻¹; solve for rep y⁻¹
  have hkey : BSD_classRep_Q (y⁻¹)
      = (BSD_classRep_Q y)⁻¹ * ((s⁻¹ * s⁻¹)) := by
    have h1 : (BSD_classRep_Q y) * BSD_classRep_Q (y⁻¹)
        = (s * s)⁻¹ := by
      simp only [hs, mul_inv_rev, inv_inv]
    calc BSD_classRep_Q (y⁻¹)
        = (BSD_classRep_Q y)⁻¹
            * ((BSD_classRep_Q y) * BSD_classRep_Q (y⁻¹)) := by
          rw [inv_mul_cancel_left]
      _ = (BSD_classRep_Q y)⁻¹ * ((s * s)⁻¹) := by rw [h1]
      _ = (BSD_classRep_Q y)⁻¹ * ((s⁻¹ * s⁻¹)) := by
          rw [mul_inv_rev]
  -- the representative of the ratio class
  obtain ⟨t, ht⟩ := BSD_classRep_mulA_Q x (y⁻¹)
  set u : BSD_SchaeferL_Qˣ := s⁻¹ * t with hu
  have hrepz : BSD_classRep_Q (x * y⁻¹)
      = BSD_classRep_Q x * (BSD_classRep_Q y)⁻¹ * (u * u) := by
    rw [ht, hkey, hu]
    ac_rfl
  -- the ratio root and its square
  set βz : BSD_SchaeferTensor_Qˣ :=
    βx * βy⁻¹ * BSD_diagUnit_Q u with hβzdef
  have hdiaguu : BSD_diagUnit_Q (u * u)
      = (BSD_diagUnit_Q u) ^ 2 := by
    rw [pow_two, BSD_diagUnit_mul_Q]
  have hβz : βz ^ 2
      = BSD_diagUnit_Q (BSD_classRep_Q (x * y⁻¹)) := by
    rw [hrepz, BSD_diagUnit_mul_Q, BSD_diagUnit_mul_Q,
      ← BSD_diagUnit_inv_Q, hdiaguu, hβzdef, mul_pow, mul_pow,
      inv_pow, hβx, hβy]
  -- the ratio class has pair (1, 1)
  have hδz : BSD_kummerDeltaOf_Q
        (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1) (x * y⁻¹)
      = 1 := by
    rw [map_mul, map_inv, hδ, mul_inv_cancel]
  have hNz : BSD_SchaeferNormSq_Q (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, hN, mul_inv_cancel]
  -- (K) + A2's criterion: the ratio sign is 1
  have hsplit := BSD_splitsAt_of_delta_eq_one_of_normSq_eq_one_Q
    𝔮 (x * y⁻¹) hNz hδz
  have hsign := (BSD_splitsAt_iff_cocycleSign_Q 𝔮 (x * y⁻¹)
    βz hβz).mp hsplit σ hσ
  -- expand the ratio sign by the csign algebra
  rw [hβzdef, BSD_cocycleSign_mul_Q, BSD_cocycleSign_mul_Q,
    BSD_cocycleSign_inv_Q, BSD_cocycleSign_diagUnit_Q,
    mul_one] at hsign
  have hne : BSD_cocycleSign_Q βy σ BSD_root0OfEmb_Q ≠ 0 :=
    BSD_cocycleSign_ne_zero_Q _ βy hβy σ _
  have hfin : BSD_cocycleSign_Q βx σ BSD_root0OfEmb_Q
      = BSD_cocycleSign_Q βx σ BSD_root0OfEmb_Q
        * (BSD_cocycleSign_Q βy σ BSD_root0OfEmb_Q)⁻¹
        * BSD_cocycleSign_Q βy σ BSD_root0OfEmb_Q := by
    rw [inv_mul_cancel_right₀ hne]
  rw [hsign, one_mul] at hfin
  exact hfin

/-! ## Part 3 — the (A3) identity and the assembly

The comparison class `Φ c` has pair
`(T1Shadow_𝔮 (res_𝔮 c), 1)` at every place: the `δ`-half
is (SQ-δ) read through the homomorphism, the `NormSq`-half
is the ker(N) landing.  By Part 2, its RelD sign is
therefore the sign of any class with that pair — the
(A3) kernel identity.  The assembly then reads
`Λ* (Φ c) = 0` off the RelD signs at the four pinned
places, through A2's criterion, `resSq`, and (d1). -/

/-- The `ℤ`-norm of `(2 : 𝓞_L)` is `2³ = 8`. -/
theorem BSD_norm_two_Q :
    Algebra.norm ℤ (2 : BSD_SchaeferOL_Q) = 8 := by
  have hfr : Module.finrank ℤ BSD_SchaeferOL_Q = 3 := by
    rw [NumberField.RingOfIntegers.rank]
    exact BSD_SchaeferL_finrank_Q
  have h2 : (2 : BSD_SchaeferOL_Q)
      = algebraMap ℤ BSD_SchaeferOL_Q 2 := by
    simp [algebraMap_int_eq]
  rw [h2, Algebra.norm_algebraMap, hfr]
  norm_num

/-- `2` is outside the contracted prime at `𝔭₁₁ₐ`
    (the prime's absolute norm is `11 ∤ 8`). -/
theorem BSD_two_not_mem_contract_place11aA_Q :
    (2 : BSD_SchaeferOL_Q)
      ∉ BSD_contractToL_Q BSD_place11aA_Q := by
  intro hmem
  have hdvd := Ideal.absNorm_dvd_norm_of_mem hmem
  rw [BSD_place11aA_contract_Q,
    BSD_SchaeferPi11aO_absNorm_Q, BSD_norm_two_Q] at hdvd
  norm_num at hdvd

/-- `2` is outside the contracted prime at `𝔭₁₁ᵦ`. -/
theorem BSD_two_not_mem_contract_place11bA_Q :
    (2 : BSD_SchaeferOL_Q)
      ∉ BSD_contractToL_Q BSD_place11bA_Q := by
  intro hmem
  have hdvd := Ideal.absNorm_dvd_norm_of_mem hmem
  rw [BSD_place11bA_contract_Q,
    BSD_SchaeferPi11bO_absNorm_Q, BSD_norm_two_Q] at hdvd
  norm_num at hdvd

/-- `2` is outside the contracted prime at `𝔭₁₃ₐ`
    (absolute norm `13 ∤ 8`). -/
theorem BSD_two_not_mem_contract_place13aA_Q :
    (2 : BSD_SchaeferOL_Q)
      ∉ BSD_contractToL_Q BSD_place13aA_Q := by
  intro hmem
  have hdvd := Ideal.absNorm_dvd_norm_of_mem hmem
  rw [BSD_place13aA_contract_Q,
    BSD_SchaeferPi13aO_absNorm_Q, BSD_norm_two_Q] at hdvd
  norm_num at hdvd

/-- `2` is outside the contracted prime at `𝔭₁₃ᵦ`
    (absolute norm `169 ∤ 8`). -/
theorem BSD_two_not_mem_contract_place13bA_Q :
    (2 : BSD_SchaeferOL_Q)
      ∉ BSD_contractToL_Q BSD_place13bA_Q := by
  intro hmem
  have hdvd := Ideal.absNorm_dvd_norm_of_mem hmem
  rw [BSD_place13bA_contract_Q,
    BSD_SchaeferPi13bO_absNorm_Q, BSD_norm_two_Q] at hdvd
  norm_num at hdvd

/-- **The `NormSq`-half of the (A3) identity**: the
    comparison class has norm `1` (the ker(N) landing).
    The `δ`-half is the landed
    `BSD_kummerDeltaOf_comparison_Q` (ACoreSigned):
    `δ_{Fix⊓D(𝔮)} (Φ c) = T1Shadow_𝔮 (res_𝔮 c)`,
    unconditional in `c`. -/
theorem BSD_normSq_comparison_Q (c : BSD_H1_contQ) :
    BSD_SchaeferNormSq_Q
        (Additive.toMul (BSD_comparison_Q c)) = 1 :=
  (BSD_SchaeferMemKerN_Q (BSD_comparison_Q c)).mp
    (BSD_comparison_mem_kerN_Q c)

/-- **The (A3) kernel identity**: the RelD sign of the
    comparison class at `𝔮` equals the RelD sign of any
    class with the same pair
    `(T1Shadow_𝔮 (res_𝔮 c), 1)` — both signs read at the
    canonical roots.  This is Part 2 applied to the
    comparison pair. -/
theorem BSD_cocycleSign_comparison_eq_Q (𝔮 : BSD_PlaceQ)
    (c : BSD_H1_contQ)
    (w : BSD_SchaeferSqClasses_Q)
    (hδw : BSD_kummerDeltaOf_Q
        (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1) w
      = BSD_T1Shadow_Q 𝔮
          (BSD_restrictionE2_Q (BSD_decompGroup_Q 𝔮.1)
            c.1))
    (hNw : BSD_SchaeferNormSq_Q w = 1)
    (σ : BSD_galoisGroup_Q)
    (hσ : σ ∈ BSD_decompGroupRel_Q 𝔮 BSD_Lfield_Q) :
    BSD_cocycleSign_Q
        (BSD_kummerRoot_Q (BSD_classRep_Q
          (Additive.toMul (BSD_comparison_Q c))))
        σ BSD_root0OfEmb_Q
      = BSD_cocycleSign_Q
          (BSD_kummerRoot_Q (BSD_classRep_Q w))
          σ BSD_root0OfEmb_Q :=
  BSD_cocycleSign_eq_of_pair_eq_Q 𝔮 _ w _ _
    (BSD_kummerRoot_sq_Q _) (BSD_kummerRoot_sq_Q _)
    ((BSD_kummerDeltaOf_comparison_Q 𝔮 c).trans
      hδw.symm)
    ((BSD_normSq_comparison_Q c).trans hNw.symm) σ hσ

/-- **The assembly (C), conditional on the RelD sign
    vanishing at the four pinned places**: if the
    canonical-root cocycle sign of `Φ c` is `1` at every
    `σ ∈ RelD(𝔮)` for `𝔮 ∈ {𝔭₁₁ₐ, 𝔭₁₁ᵦ, 𝔭₁₃ₐ, 𝔭₁₃ᵦ}`
    (the A-places of `Λ*`), then `Λ* (Φ c) = 0`, in the
    SUnitGen-carrying consumer form γ-red expects.  The
    sign vanishing is the remaining (B-generic) content;
    by the (A3) identity above it is a statement about
    the pair `(T1Shadow_𝔮 (res_𝔮 c), 1)` alone. -/
theorem BSD_LambdaStarPin_comparison_of_sign_Q
    (hS : BSD_SchaeferSUnitGen_Q) (c : BSD_H1_contQ)
    (hc : ∀ (𝔮 : BSD_PlaceQ), c ∈ BSD_localCondCont_Q
      (BSD_decompGroup_Q 𝔮.1))
    (hSign : ∀ (𝔮 : BSD_PlaceQ),
      (𝔮 = BSD_place11aA_Q ∨ 𝔮 = BSD_place11bA_Q
        ∨ 𝔮 = BSD_place13aA_Q ∨ 𝔮 = BSD_place13bA_Q) →
      ∀ σ ∈ BSD_decompGroupRel_Q 𝔮 BSD_Lfield_Q,
        BSD_cocycleSign_Q
          (BSD_kummerRoot_Q (BSD_classRep_Q
            (Additive.toMul (BSD_comparison_Q c))))
          σ BSD_root0OfEmb_Q = 1) :
    BSD_LambdaStarPin_Q
      (Additive.toMul (BSD_comparison_Q c)) = 0 := by
  have key : ∀ (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
      (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π
        = 1)
      (h2 : (2 : BSD_SchaeferOL_Q)
        ∉ BSD_contractToL_Q 𝔮)
      (hor : 𝔮 = BSD_place11aA_Q ∨ 𝔮 = BSD_place11bA_Q
        ∨ 𝔮 = BSD_place13aA_Q ∨ 𝔮 = BSD_place13bA_Q),
      BSD_legPinA_Q 𝔮 π hπ
        (Additive.toMul (BSD_comparison_Q c)) = 0 := by
    intro 𝔮 π hπ h2 hor
    have hsplit : BSD_splitsAt_Q 𝔮
        (Additive.toMul (BSD_comparison_Q c)) :=
      (BSD_splitsAt_iff_cocycleSign_Q 𝔮 _ _
        (BSD_kummerRoot_sq_Q _)).mpr
        (fun σ hσ => hSign 𝔮 hor σ hσ)
    have hres : BSD_resSq_Q 𝔮
        (Additive.toMul (BSD_comparison_Q c)) :=
      BSD_resSq_of_splitsAt_Q 𝔮 _ h2 hsplit
    exact ((BSD_resSq_iff_even_and_legPinA_Q 𝔮 π hπ _).mp
      hres).2
  rw [← BSD_LambdaStarPinA_eq_LambdaStarPin_Q]
  unfold BSD_LambdaStarPinA_Q
  rw [key BSD_place11aA_Q BSD_pin11aA_Q
      BSD_pin11aA_valuationFrac_placeA_Q
      BSD_two_not_mem_contract_place11aA_Q (Or.inl rfl),
    key BSD_place11bA_Q BSD_pin11bA_Q
      BSD_pin11bA_valuationFrac_placeA_Q
      BSD_two_not_mem_contract_place11bA_Q
      (Or.inr (Or.inl rfl)),
    key BSD_place13aA_Q BSD_pin13aA_Q
      BSD_pin13aA_valuationFrac_placeA_Q
      BSD_two_not_mem_contract_place13aA_Q
      (Or.inr (Or.inr (Or.inl rfl))),
    key BSD_place13bA_Q BSD_pin13bA_Q
      BSD_pin13bA_valuationFrac_placeA_Q
      BSD_two_not_mem_contract_place13bA_Q
      (Or.inr (Or.inr (Or.inr rfl)))]
  simp

/-- **Multiplicativity of the RelD sign**: at
    `σ ∈ RelD(𝔮)`, the canonical-root cocycle sign is a
    homomorphism in the class.  The product root
    (canonical roots of the factors, adjusted by the
    square from `BSD_classRep_mulA_Q`) is a root of the
    product class, so Part 2 identifies its sign with
    the canonical sign of the product; Part 1 expands
    the product root's sign.  Together with Part 2 this
    says the RelD sign factors through the pair map
    `(δ_{Fix⊓D(𝔮)}, NormSq)` as a homomorphism on its
    image. -/
theorem BSD_cocycleSign_kummerRoot_mul_Q (𝔮 : BSD_PlaceQ)
    (x y : BSD_SchaeferSqClasses_Q)
    (σ : BSD_galoisGroup_Q)
    (hσ : σ ∈ BSD_decompGroupRel_Q 𝔮 BSD_Lfield_Q) :
    BSD_cocycleSign_Q
        (BSD_kummerRoot_Q (BSD_classRep_Q (x * y)))
        σ BSD_root0OfEmb_Q
      = BSD_cocycleSign_Q
          (BSD_kummerRoot_Q (BSD_classRep_Q x))
          σ BSD_root0OfEmb_Q
        * BSD_cocycleSign_Q
          (BSD_kummerRoot_Q (BSD_classRep_Q y))
          σ BSD_root0OfEmb_Q := by
  obtain ⟨t, ht⟩ := BSD_classRep_mulA_Q x y
  have hβ : (BSD_kummerRoot_Q (BSD_classRep_Q x)
      * BSD_kummerRoot_Q (BSD_classRep_Q y)
      * BSD_diagUnit_Q t) ^ 2
      = BSD_diagUnit_Q (BSD_classRep_Q (x * y)) := by
    rw [ht, mul_pow, mul_pow, BSD_kummerRoot_sq_Q,
      BSD_kummerRoot_sq_Q, pow_two,
      ← BSD_diagUnit_mul_Q t t,
      ← BSD_diagUnit_mul_Q (BSD_classRep_Q x)
        (BSD_classRep_Q y),
      ← BSD_diagUnit_mul_Q
        (BSD_classRep_Q x * BSD_classRep_Q y) (t * t)]
  have h1 : BSD_cocycleSign_Q
        (BSD_kummerRoot_Q (BSD_classRep_Q (x * y)))
        σ BSD_root0OfEmb_Q
      = BSD_cocycleSign_Q
          (BSD_kummerRoot_Q (BSD_classRep_Q x)
            * BSD_kummerRoot_Q (BSD_classRep_Q y)
            * BSD_diagUnit_Q t)
          σ BSD_root0OfEmb_Q :=
    BSD_cocycleSign_eq_of_pair_eq_Q 𝔮 (x * y) (x * y)
      _ _ (BSD_kummerRoot_sq_Q _) hβ rfl rfl σ hσ
  rw [h1, BSD_cocycleSign_mul_Q, BSD_cocycleSign_mul_Q,
    BSD_cocycleSign_diagUnit_Q, mul_one]

end Towers.BSD
