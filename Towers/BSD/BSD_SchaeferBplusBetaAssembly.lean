import Towers.BSD.BSD_SchaeferBplusBetaSignTransport
import Towers.BSD.BSD_SchaeferACoreCriteria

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

end Towers.BSD
