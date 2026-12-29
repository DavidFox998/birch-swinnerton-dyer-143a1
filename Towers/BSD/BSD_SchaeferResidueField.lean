import Towers.BSD.BSD_KolyvaginGrounding

namespace Towers.BSD

/-! # (γ) layer, S-G1a: residue fields of places

The target lemma: every prime of `BSD_IntClosureQ` — the
ring of all algebraic integers, `integralClosure ℤ ℚ̄` —
is maximal. At this pin this is Mathlib's dimension
theory: `ℤ` has `Ring.DimensionLEOne` (it is a principal
ideal ring), and `Ring.DimensionLEOne` passes to integral
closures (`Ring.DimensionLEOne.integralClosure`), so a
nonzero prime of `BSD_IntClosureQ` is maximal by
`Ideal.IsPrime.isMaximal`. On the lemma, the residue
field of a place, its canonical map, and the
characteristic statement: the residue field at `𝔮` has
characteristic `p`, where `p` is the rational prime below
`𝔮` — the prime generating the contraction of `𝔮` to `ℤ`.

Statement sheet S-G1a (STATEMENT-SHEET-2026-12-23).
Model-internal. No finiteness / Sel² = 0 / Ш[2] = 0
claim. -/

/-- **S-G1a, the target lemma**: every place prime of
    the ring of all algebraic integers is maximal.
    `BSD_IntClosureQ` is the integral closure of `ℤ` in
    `ℚ̄`; dimension ≤ 1 passes from `ℤ` to the integral
    closure, and in dimension ≤ 1 a nonzero prime is
    maximal. -/
theorem BSD_place_isMaximal_Q (𝔮 : BSD_PlaceQ) :
    𝔮.1.IsMaximal :=
  Ideal.IsPrime.isMaximal 𝔮.2.1 𝔮.2.2

/-- **S-G1a, the residue field of a place**: the
    quotient of the ring of all algebraic integers by
    the place prime. A field by
    `BSD_place_isMaximal_Q`. -/
noncomputable def BSD_residueField_Q (𝔮 : BSD_PlaceQ) :
    Type :=
  BSD_IntClosureQ ⧸ 𝔮.1

/-- The residue field of a place is a field. -/
noncomputable instance (𝔮 : BSD_PlaceQ) :
    Field (BSD_residueField_Q 𝔮) := by
  haveI := BSD_place_isMaximal_Q 𝔮
  exact Ideal.Quotient.field 𝔮.1

/-- The canonical map to the residue field: the
    quotient map at the place prime. -/
noncomputable def BSD_toResidueField_Q (𝔮 : BSD_PlaceQ) :
    BSD_IntClosureQ →+* BSD_residueField_Q 𝔮 :=
  Ideal.Quotient.mk 𝔮.1

/-- The canonical map is the quotient map. -/
theorem BSD_toResidueField_Q_apply (𝔮 : BSD_PlaceQ)
    (x : BSD_IntClosureQ) :
    BSD_toResidueField_Q 𝔮 x = Ideal.Quotient.mk 𝔮.1 x :=
  rfl

/-- **S-G1a, the characteristic of the residue field**:
    there is a rational prime `p` below the place `𝔮` —
    `(p : BSD_IntClosureQ)` lies in `𝔮` — and the
    residue field at `𝔮` has characteristic `p`. The
    prime generates the contraction of `𝔮` to `ℤ`, a
    nonzero prime ideal of `ℤ` (nonzero because the
    extension is integral and `𝔮 ≠ ⊥`, by
    `Ideal.IsIntegral.under_ne_bot`). -/
theorem BSD_residueField_charP_Q (𝔮 : BSD_PlaceQ) :
    ∃ p : ℕ, p.Prime ∧ (p : BSD_IntClosureQ) ∈ 𝔮.1 ∧
      CharP (BSD_residueField_Q 𝔮) p := by
  classical
  haveI := 𝔮.2.1
  -- the contraction of `𝔮` to `ℤ`: prime, nonzero, not top
  have hJprime : (𝔮.1.under ℤ).IsPrime := inferInstance
  have hJne : 𝔮.1.under ℤ ≠ ⊥ :=
    Ideal.IsIntegral.under_ne_bot ℤ 𝔮.2.2
  have hJtop : 𝔮.1.under ℤ ≠ ⊤ := by
    intro h
    have h1 : (1 : ℤ) ∈ 𝔮.1.under ℤ := by simp [h]
    rw [Ideal.mem_under] at h1
    simp only [map_one] at h1
    exact 𝔮.2.1.ne_top ((Ideal.eq_top_iff_one 𝔮.1).mpr h1)
  -- a generator of the contraction; `ℤ` is a PID
  obtain ⟨n, hn⟩ : ∃ n : ℤ, 𝔮.1.under ℤ = Ideal.span {n} :=
    ⟨Submodule.IsPrincipal.generator _,
      (Submodule.IsPrincipal.span_singleton_generator _).symm⟩
  have hn0 : n ≠ 0 := by
    intro h
    apply hJne
    rw [hn, h]
    simp
  have hnprime : Prime n := by
    rw [hn] at hJprime
    exact (Ideal.span_singleton_prime hn0).mp hJprime
  refine ⟨n.natAbs, Int.prime_iff_natAbs_prime.mp hnprime, ?_, ?_⟩
  · -- `(p : IntClosureQ) ∈ 𝔮`, for `p = n.natAbs`
    rw [← map_natCast (algebraMap ℤ BSD_IntClosureQ) n.natAbs,
      ← Ideal.mem_under, hn, Ideal.mem_span_singleton]
    exact (Int.associated_natAbs n).dvd
  · -- `CharP` of the quotient, from the contraction
    refine ⟨fun a => ?_⟩
    show (a : BSD_IntClosureQ ⧸ 𝔮.1) = 0 ↔ n.natAbs ∣ a
    rw [← map_natCast (Ideal.Quotient.mk 𝔮.1) a,
      Ideal.Quotient.eq_zero_iff_mem,
      ← map_natCast (algebraMap ℤ BSD_IntClosureQ) a,
      ← Ideal.mem_under, hn, Ideal.mem_span_singleton,
      ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]

end Towers.BSD
