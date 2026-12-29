import Towers.BSD.BSD_SchaeferSUnitGen
import Towers.BSD.BSD_SchaeferHalving

namespace Towers.BSD

open WeierstrassCurve

-- hL identity in L
theorem test_hL :
    BSD_SchaeferDescentElt_Q 16
      = (BSD_SchaeferTheta_Q - 3)
        * (BSD_SchaeferElt_Q (2/13) (-4/13) (3/52)) ^ 2 := by
  have h1 : BSD_SchaeferDescentElt_Q 16
      = BSD_SchaeferElt_Q 16 (-1) 0 := by
    simp only [BSD_SchaeferDescentElt_Q, BSD_SchaeferElt_Q]
    push_cast
    ring
  rw [h1]
  simp only [BSD_SchaeferElt_Q, eq_ratCast]
  push_cast
  linear_combination (-(9/2704 : BSD_SchaeferL_Q)
    * BSD_SchaeferTheta_Q ^ 2
    + (87/2704 : BSD_SchaeferL_Q) * BSD_SchaeferTheta_Q
    - (97/676 : BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q

-- hvec
theorem test_hvec : (![1, 0, 0, 0, 0, 0, 1] : Fin 7 → ZMod 2)
    = Pi.single 0 1 + Pi.single 6 1 := by
  ext i
  fin_cases i <;> simp

-- Units.val of mk0 product
theorem test_mk0 (w : BSD_SchaeferL_Q) (hw : w ≠ 0)
    (z : BSD_SchaeferL_Q) (hz : z ≠ 0) :
    Units.mk0 (z * w ^ 2) (mul_ne_zero hz (pow_ne_zero 2 hw))
      = Units.mk0 z hz * (Units.mk0 w hw) ^ 2 := by
  apply Units.ext
  simp only [Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_mk0]

end Towers.BSD
