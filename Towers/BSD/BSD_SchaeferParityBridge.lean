import Towers.BSD.BSD_SchaeferLocalCondI
import Towers.BSD.BSD_SchaeferGammaNorm

namespace Towers.BSD

/-! # (MISSING-3)′: the `L`-side parity bridges at `𝔭₁₁ₐ` and `𝔭₁₃ₐ`

The consumer inputs of `BSD_gammaTransport_Q` are
coordinate vanishings: (hα) `e 3 = 0` at the prime
11 and (hβ) `e 1 = 0` at the prime 13. The intrinsic
`L`-side readout of the coordinate class
`BSD_SchaeferP_Q e` at a prime `𝔭` is the parity
`BSD_valuationParity_Q 𝔭 (P e)`. This module lands
the bridge between the two at the two primes where
the factorization tables are diagonal:

  `Even (valuationParity_{𝔭₁₁ₐ} (P e)) ↔ e 3 = 0`,
  `Even (valuationParity_{𝔭₁₃ₐ} (P e)) ↔ e 5 = 0`.

The first is exactly (RI-11), the row identity of
(MISSING-3)′ at the prime 11, on the `L` side: for
`e` with `CoordHom e = Φ c` it says the parity of
`Φ c` at `𝔭₁₁ₐ` vanishes iff `e 3 = 0`. The second
is the parity half of `BSD_resSq_Q` at a place above
13 contracting to `𝔭₁₃ₐ` (the residue half is the
unit part, not treated here). The proof is the
landed chain `BSD_classOf_W0Unit_Q` +
`BSD_even_valuationParity_iff_Q` +
`BSD_valuationFrac_spec_Q` at the presentation
`(W0 e, 1)` + the factorization tables
(`BSD_SchaeferFactorization_W0_Q` with
`..._at_pi11aO_Q` / `..._at_pi13aO_Q`).

This module is `L`-side only: it does not produce
the parity of `Φ c` from the channel (that is
component (ii) of (MISSING-3)′, stopped in
MISSING3-RECORD-2026-12-24), and it discharges no
consumer of `BSD_gammaTransport_Q`. Model-internal.
No finiteness / Sel² = 0 / Ш[2] = 0 claim. -/

/-- The parity bridge at a prime with a diagonal
    factorization table: the parity of the coordinate
    class at `𝔭` is the `own`-th coordinate. -/
theorem BSD_even_valuationParity_of_table_Q
    {𝔭 : Ideal BSD_SchaeferOL_Q} {own : Fin 7}
    (htab : ∀ j, (factorization
        (Ideal.span {BSD_SchaeferUO_Q j})) 𝔭
      = if j = own then 1 else 0)
    (e : Fin 7 → ZMod 2) :
    Even (BSD_valuationParity_Q 𝔭 (BSD_SchaeferP_Q e))
      ↔ e own = 0 := by
  rw [← BSD_classOf_W0Unit_Q, BSD_even_valuationParity_iff_Q]
  have hfrac : BSD_valuationFrac_Q 𝔭
        (BSD_SchaeferW0Unit_Q e) = ((e own).val : ℤ) := by
    have hpres : (BSD_SchaeferW0Unit_Q e :
          BSD_SchaeferL_Q)
        = ((BSD_SchaeferW0_Q e : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q)
          / ((1 : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) := by
      rw [BSD_W0Unit_coe_Q]
      simp
    have hspec := BSD_valuationFrac_spec_Q 𝔭
      (u := BSD_SchaeferW0Unit_Q e)
      (z₁ := BSD_SchaeferW0_Q e) (z₂ := 1) one_ne_zero
      hpres
    rw [hspec, BSD_SchaeferFactorization_W0_Q htab]
    have htop : (factorization
          (Ideal.span {(1 : BSD_SchaeferOL_Q)}) 𝔭 : ℤ)
        = 0 := by
      rw [Ideal.span_singleton_one]
      simp [BSD_SchaeferFactorization_top_Q]
    rw [htop, sub_zero]
  rw [hfrac]
  constructor
  · exact fun h => BSD_zmod2_eq_zero_of_even_val_Q h
  · intro h
    rw [h]
    simp

/-- **The parity bridge at `𝔭₁₁ₐ`**: the parity of
    the coordinate class at `𝔭₁₁ₐ` is the third
    coordinate. For `e` with `CoordHom e = Φ c` this
    is (RI-11): the parity of `Φ c` at `𝔭₁₁ₐ`
    vanishes iff `e 3 = 0`, i.e. iff (hα) holds. -/
theorem BSD_even_valuationParity_pi11a_P_Q
    (e : Fin 7 → ZMod 2) :
    Even (BSD_valuationParity_Q
        (Ideal.span {BSD_SchaeferPi11aO_Q})
        (BSD_SchaeferP_Q e)) ↔ e 3 = 0 :=
  BSD_even_valuationParity_of_table_Q
    BSD_SchaeferFactorization_at_pi11aO_Q e

/-- **The parity bridge at `𝔭₁₃ₐ`**: the parity of
    the coordinate class at `𝔭₁₃ₐ` is the fifth
    coordinate. This is the parity half of
    `BSD_resSq_Q` at a place above 13 contracting to
    `𝔭₁₃ₐ`: for `e` with `CoordHom e = Φ c` it
    vanishes iff `e 5 = 0` (already supplied for
    `Φ c` by `BSD_gammaNorm_coords_Q`). -/
theorem BSD_even_valuationParity_pi13a_P_Q
    (e : Fin 7 → ZMod 2) :
    Even (BSD_valuationParity_Q
        (Ideal.span {BSD_SchaeferPi13aO_Q})
        (BSD_SchaeferP_Q e)) ↔ e 5 = 0 :=
  BSD_even_valuationParity_of_table_Q
    BSD_SchaeferFactorization_at_pi13aO_Q e

end Towers.BSD
