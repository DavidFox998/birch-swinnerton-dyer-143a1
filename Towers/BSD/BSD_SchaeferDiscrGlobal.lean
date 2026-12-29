import Towers.BSD.BSD_SchaeferRestrictionInterface
import Towers.BSD.BSD_SchaeferACoreSigned
import Towers.BSD.BSD_SchaeferComparison
import Towers.BSD.BSD_SchaeferKummerComp

namespace Towers.BSD

/-! # (d) kernel, piece (d2): the ∏ discr component
    evaluation at global points (zero + generic)

Part of the (d) kernel build under David's T-MEP
2026-12-26 11:04 PST (REROUTE-RECORD-2026-12-26.md).
The discrepancy factor `discr_𝔮(P)` of (SQ-δ),
evaluated at a GLOBAL point `P = of_global P₀`:
in the zero and generic cases it is `1` — the
transfer class of a global point is `δ_alg P₀`
(piece (a2)), whose `Fix ⊓ D` Kummer class is the
T1-shadow of the restricted global Kummer class
(the (K) δ-half through the comparison
compatibility `Φ ∘ kummerClassGlobal = δ_alg`),
and the denominator of `discr` is the same
T1-shadow by (D7). The E2 case (`2 • P₀.1 = 0`,
`P₀ ≠ 0`) is NOT evaluated here: its transfer
class is the single class of `f′(θ)` (G4), and
the ratio of its `δ` to the T1-shadow of the
torsion Kummer class is the named remaining
joint of the discr evaluation. Model-internal.
No finiteness / Sel² = 0 / Ш[2] = 0 claim. -/

open Classical in
/-- **The `δ` of the transfer class at a generic
    global point is the T1-shadow of its Kummer
    class** — the numerator evaluation behind
    `discr = 1`. -/
theorem BSD_kummerDeltaOf_readoutTransferClass_of_global_Q
    (𝔮 : BSD_PlaceQ) (P₀ : BSD_kummerDomain_Q ⊤)
    (hP : P₀ ≠ 0) (hP2 : 2 • P₀.1 ≠ 0) :
    BSD_kummerDeltaOf_Q
        (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
        (BSD_readoutTransferClass_Q 𝔮
          (BSD_kummerDomain_of_global_Q
            (BSD_decompGroup_Q 𝔮.1) P₀))
      = BSD_T1Shadow_Q 𝔮
          (BSD_kummerClass_Q (BSD_decompGroup_Q 𝔮.1)
            (BSD_kummerDomain_of_global_Q
              (BSD_decompGroup_Q 𝔮.1) P₀)) := by
  rw [BSD_readoutTransferClass_of_global_generic_Q
    𝔮 P₀ hP hP2]
  have hcomp : BSD_deltaAlg_Q P₀
      = BSD_comparison_Q (BSD_kummerClassCont_Q P₀) :=
    (BSD_comparison_kummerClassGlobal_Q P₀).symm
  rw [hcomp, BSD_kummerDeltaOf_comparison_Q]
  have h1 : (BSD_kummerClassCont_Q P₀).1
      = BSD_kummerClassGlobal_Q P₀ := rfl
  rw [h1, BSD_restrictionE2_Q_kummerClassGlobal_Q_eq]

open Classical in
/-- **∏ discr evaluation, generic case**:
    `discr_𝔮` at a generic global point is `1`. -/
theorem BSD_discr_of_global_generic_Q
    (𝔮 : BSD_PlaceQ) (P₀ : BSD_kummerDomain_Q ⊤)
    (hP : P₀ ≠ 0) (hP2 : 2 • P₀.1 ≠ 0) :
    BSD_discr_Q 𝔮
        (BSD_kummerDomain_of_global_Q
          (BSD_decompGroup_Q 𝔮.1) P₀)
      = 1 := by
  unfold BSD_discr_Q
  rw [BSD_kummerDeltaOf_readoutTransferClass_of_global_Q
      𝔮 P₀ hP hP2,
    BSD_kummerDeltaInv_T1Shadow_Q, mul_inv_cancel]

/-- **∏ discr evaluation, zero case**:
    `discr_𝔮` at the zero global point is `1`. -/
theorem BSD_discr_of_global_zero_Q (𝔮 : BSD_PlaceQ) :
    BSD_discr_Q 𝔮
        (BSD_kummerDomain_of_global_Q
          (BSD_decompGroup_Q 𝔮.1) 0)
      = 1 := by
  rw [BSD_kummerDomain_of_global_Q_zero]
  have hrtc : BSD_readoutTransferClass_Q 𝔮 0 = 1 := by
    unfold BSD_readoutTransferClass_Q
    rw [dite_eq_left rfl]
  unfold BSD_discr_Q
  rw [hrtc, map_one, BSD_kummerDeltaInv_T1Shadow_Q,
    BSD_kummerClass_Q_zero, BSD_T1Shadow_zero_Q,
    mul_inv_cancel]

end Towers.BSD
