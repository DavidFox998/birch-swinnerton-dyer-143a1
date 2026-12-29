/- BSD_SchaeferG2Star.lean — G2 brick, part 0: the (★)
   product identity. For an affine Kbar point `P` of `E`,
   the product of the three sibling readout factors
   `4x − θᵢ` over the root set of the Schaefer cubic is
   `16(2y+1)²` — the polynomial identity `f(4x) =
   16(2y+1)²` on the curve. This is the (★) input of the
   (G2-τ) 13a sum evaluation (READOUT-RECORD §J.7-CONT):
   in the completion at `𝔮₁₃ₐ` it reads
   `v(z⁽¹⁾) + v(z⁽²⁾) + v(z⁽³⁾) = 2·v(2y+1)`.

   Model-internal. No finiteness / Sel² = 0 / Ш[2] = 0
   claim. (hγ) is untouched by this module. -/

import Towers.BSD.BSD_SchaeferKummerEval
import Towers.BSD.BSD_SchaeferE2TransferEval

namespace Towers.BSD

open Polynomial

open Classical in
/-- (★) for an affine Kbar point: the product of the three
    sibling readout factors is `16(2y+1)^2`. -/
theorem BSD_star_identity_Q (P : BSD_E143Points BSD_KbarQ)
    (hP : P ≠ 0) :
    ∏ r : BSD_SchaeferRootSet_Q, (4 * BSD_pointX_Q P - r.1)
      = 16 * (2 * BSD_pointY_Q P + 1) ^ 2 := by
  obtain ⟨x, y, hns, hPt⟩ : ∃ x y, ∃ h :
      WeierstrassCurve.Affine.Nonsingular
        (BSD_E143.baseChange BSD_KbarQ) x y,
      P = WeierstrassCurve.Affine.Point.some x y h := by
    cases hPt : P with
    | zero => exact absurd hPt hP
    | some x y hh => exact ⟨x, y, hh, rfl⟩
  have hx : BSD_pointX_Q P = x := by rw [hPt]; rfl
  have hy : BSD_pointY_Q P = y := by rw [hPt]; rfl
  have heq : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2 := by
    have h1 := (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
    simp only [WeierstrassCurve.baseChange,
      WeierstrassCurve.map, BSD_E143] at h1
    norm_num at h1
    linear_combination h1
  rw [hx, hy]
  have hprod : ∏ r : BSD_SchaeferRootSet_Q, (4 * x - r.1)
      = BSD_cubicK_Q.eval (4 * x) := by
    rw [BSD_cubicK_eq_prod_Q, Polynomial.eval_prod]
    show ∏ r : ↥(BSD_cubicK_Q.roots.toFinset), (4 * x - r.1)
      = ∏ j ∈ BSD_cubicK_Q.roots.toFinset, eval (4 * x) (X - C j)
    rw [Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro r _
    simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [hprod, BSD_cubicK_eq_Q]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  linear_combination -64 * heq

end Towers.BSD
