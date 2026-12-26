import Towers.BSD.BSD_SchaeferGammaNorm
import Towers.BSD.BSD_SchaeferLocalCondT
import Towers.BSD.BSD_SchaeferLocalCondI
import Towers.BSD.BSD_SchaeferComparison
import Towers.BSD.BSD_SchaeferBplusG1

namespace Towers.BSD

/-! # (γ-red): the transport reduction

The (γ) transport `LC-T ≤ LC-I` reduces, by the
landed algebra, to exactly three local inputs on a
continuous Selmer class `c` (locally Kummer at every
place), beyond the S-unit generation hypothesis
`BSD_SchaeferSUnitGen_Q` (fallback (ii), carried as a
hypothesis argument):

* (γ-out) the parity outside `S`:
  `Even (BSD_valuationParity_Q 𝔭 (Φ c))` at every
  prime outside `S` — the `probe_gamma_out_prop`
  shape; landed only for point classes
  (`BSD_even_parity_outside_S_Q`);
* (α) at `𝔭₁₁ₐ`: the coordinates of `Φ c` satisfy
  `e 3 = 0`;
* (β) at `𝔭₁₃ₐ`: the pinned `Λ*` of `Φ c`
  vanishes — consumed in the SUnitGen-carrying
  (A-SIGNED-β) form (the landed restricted-β
  package's shape: SUnitGen as an explicit
  hypothesis argument), and turned into the
  coordinate conclusion `e 1 = 0` inside the
  proof by G1 (`Λ*_pin (P e) = e 1` on the span).
  Re-route of 2026-12-26 (David's T-MEP): the
  earlier hypothesis-free coordinate shape at
  this site was a consumer-shape mismatch only —
  the fence-clean supply carries SUnitGen, and
  SUnitGen is a named hypothesis of the end
  state, supplied on the assembly's face.

Indeed: (γ-out) + SUnitGen puts `Φ c` in the span;
the norm equations (γ-norm, from `Φ c ∈ ker N`)
give `e 2 = 0`, `e 5 = 0`, `e 3 = e 4` and the sign
equation; with (α), (β) every one of the ten LC-I
rows vanishes. The transport is the `≤`, stated
exactly; `LC-T = LC-I` is not claimed. Model-internal.
No finiteness / Sel² = 0 / Ш[2] = 0 claim. -/

/-- **(γ-red), per class.** Under SUnitGen and the
    three named local inputs (γ-out), (α), (β), the
    comparison value of a continuous Selmer class
    lies in LC-I. The (β) input is consumed in its
    SUnitGen-carrying (A-SIGNED-β) form — the
    pinned `Λ*` of `Φ c` vanishes, the supply
    taking SUnitGen as an explicit hypothesis
    argument — and the coordinate `e 1 = 0` is
    derived from it by G1 on the span. -/
theorem BSD_gammaTransport_mem_Q
    (hS : BSD_SchaeferSUnitGen_Q)
    (c : BSD_H1_contQ)
    (hc : ∀ 𝔮 : BSD_PlaceQ, c ∈ BSD_localCondCont_Q
      (BSD_decompGroup_Q 𝔮.1))
    (hγ : ∀ 𝔭 : BSD_SchaeferPrimeOutsideS_Q,
      Even (BSD_valuationParity_Q 𝔭.1
        (Additive.toMul (BSD_comparison_Q c))))
    (hα : ∀ e : Fin 7 → ZMod 2,
      BSD_SchaeferCoordHom_Q e = BSD_comparison_Q c
        → e 3 = 0)
    (hβ : BSD_SchaeferSUnitGen_Q →
      BSD_LambdaStarPin_Q
        (Additive.toMul (BSD_comparison_Q c)) = 0) :
    BSD_comparison_Q c ∈ BSD_localCondAlg_Q := by
  have hspan : BSD_comparison_Q c
      ∈ BSD_SchaeferSpan_Q := hS _ hγ
  obtain ⟨e, he⟩ := AddMonoidHom.mem_range.mp hspan
  have hN : BSD_SchaeferNormSq_Q (BSD_SchaeferP_Q e)
      = 1 := by
    have h1 : BSD_SchaeferP_Q e
        = Additive.toMul (BSD_comparison_Q c) :=
      congrArg Additive.toMul he
    rw [h1]
    exact (BSD_SchaeferMemKerN_Q _).mp
      (BSD_comparison_mem_kerN_Q c)
  obtain ⟨h2, h5, h34, hsign⟩ :=
    BSD_gammaNorm_coords_Q e hN
  have h3 : e 3 = 0 := hα e he
  have h1 : e 1 = 0 := by
    have he' : BSD_SchaeferP_Q e
        = Additive.toMul (BSD_comparison_Q c) := by
      have h2 : BSD_SchaeferCoordHom_Q e
          = Additive.ofMul (BSD_SchaeferP_Q e) := rfl
      rw [h2] at he
      exact congrArg Additive.toMul he
    have hβ' := hβ hS
    rw [← he', BSD_LambdaStarPin_eq_coord_one_Q]
      at hβ'
    exact hβ'
  have h4 : e 4 = 0 := h34.symm.trans h3
  have h06 : e 0 + e 6 = 0 := by
    linear_combination hsign - h1 - h3
  refine (BSD_mem_localCondAlg_Q _).mpr ⟨e, ?_, he⟩
  intro r hr
  simp only [BSD_SchaeferLocalRows_Q, Finset.mem_insert,
    Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl
  · simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven, h2]
  · simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven, h1]
  · simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven, h3, h4,
      h5]
  · simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven, h1, h4,
      h06]
  · simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven, h3]
  · simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven, h1, h2,
      h5, h06]
  · simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven, h4]
  · simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven, h5]
  · simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven, h1, h3,
      h4]
  · simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven, h1, h2,
      h5]

/-- **(γ-red), the transport.** Under SUnitGen and
    the three named local inputs (γ-out), (α), (β) —
    each a statement about continuous Selmer classes —
    `BSD_localCondT_Q ≤ BSD_localCondAlg_Q`. The (β)
    input is the (hβ)-mem in its re-routed
    SUnitGen-carrying form: at each class carrying
    the local conditions, the supply takes SUnitGen
    as an explicit hypothesis argument and concludes
    the pinned `Λ*` vanishing of `Φ c`
    ((A-SIGNED-β)). -/
theorem BSD_gammaTransport_Q
    (hS : BSD_SchaeferSUnitGen_Q)
    (hγ : ∀ c : BSD_H1_contQ,
      (∀ 𝔮 : BSD_PlaceQ, c ∈ BSD_localCondCont_Q
        (BSD_decompGroup_Q 𝔮.1)) →
      ∀ 𝔭 : BSD_SchaeferPrimeOutsideS_Q,
        Even (BSD_valuationParity_Q 𝔭.1
          (Additive.toMul (BSD_comparison_Q c))))
    (hα : ∀ c : BSD_H1_contQ, ∀ e : Fin 7 → ZMod 2,
      BSD_SchaeferCoordHom_Q e = BSD_comparison_Q c
        → e 3 = 0)
    (hβ : ∀ c : BSD_H1_contQ,
      (∀ 𝔮 : BSD_PlaceQ, c ∈ BSD_localCondCont_Q
        (BSD_decompGroup_Q 𝔮.1)) →
      BSD_SchaeferSUnitGen_Q →
      BSD_LambdaStarPin_Q
        (Additive.toMul (BSD_comparison_Q c)) = 0) :
    BSD_localCondT_Q ≤ BSD_localCondAlg_Q := by
  intro x hx
  rw [BSD_mem_localCondT_Q] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  exact BSD_gammaTransport_mem_Q hS c hc (hγ c hc)
    (hα c) (hβ c hc)

end Towers.BSD
