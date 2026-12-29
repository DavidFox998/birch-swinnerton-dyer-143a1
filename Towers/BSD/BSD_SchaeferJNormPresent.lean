import Towers.BSD.BSD_SchaeferG3Norm

namespace Towers.BSD

/-! # J component (a): norm integrality — the `Ñ` presentation

The norm unit of a fibre unit `w` (valuation `0` at
every prime of `𝓞_{Mˢ}` above `𝔭T`) has an integral
presentation: its base unit part at `𝔭T` is the
ratio of the residues of the integer norms of any
presentation of `w`.  The integrality core is
Mathlib's `Algebra.intNorm` (the norm of an integral
element is integral, via `isIntegral_norm` inside
`Algebra.intNormAux`); what is built here is the
presentation transport in the house vocabulary:
`Algebra.algebraMap_intNorm` identifies the coercion
of the integer norm with `BSD_normOf_Q` (which is
`Algebra.norm` on the nose, `BSD_SchaeferNormCompat`).

Model-internal.  No finiteness / Sel² = 0 /
Ш[2] = 0 claim. -/

open scoped Classical

section JNormPresent

variable {M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
  [FiniteDimensional ↥BSD_Lfield_Q ↥M]
  [FiniteDimensional ℚ ↥BSD_Lfield_Q]
  [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)]

/-- The coercion of the integer norm of `x` to the
    field is the fixed-extension norm of `x` read in
    `M`. -/
theorem BSD_intNorm_coe_eq_normOf_Q
    (x : BSD_OLOf_Q (M.restrictScalars ℚ)) :
    ((Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) x
      : BSD_OLOf_Q BSD_Lfield_Q) : ↥BSD_Lfield_Q)
      = BSD_normOf_Q M ((x : ↥(M.restrictScalars ℚ)) : ↥M) := by
  have h := Algebra.algebraMap_intNorm
    (A := BSD_OLOf_Q BSD_Lfield_Q)
    (B := BSD_OLOf_Q (M.restrictScalars ℚ))
    (K := ↥BSD_Lfield_Q) (L := ↥(M.restrictScalars ℚ)) x
  exact h

/-- The integer norm of a nonzero element is
    nonzero. -/
theorem BSD_intNorm_ne_zero_Q
    {x : BSD_OLOf_Q (M.restrictScalars ℚ)} (hx : x ≠ 0) :
    Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) x ≠ 0 := by
  intro h
  have h2 : ((Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
      (BSD_OLOf_Q (M.restrictScalars ℚ)) x
      : BSD_OLOf_Q BSD_Lfield_Q) : ↥BSD_Lfield_Q) ≠ 0 :=
    BSD_intNorm_coe_eq_normOf_Q x ▸
      BSD_normOf_ne_zero_Q M _
        (BSD_OLOf_coe_ne_zero_Q _ hx)
  exact h2 (by rw [h]; rfl)

/-- The norm unit of a fibre unit has valuation
    zero at the base prime. -/
theorem BSD_valuationFracOf_normUnit_eq_zero_Q
    (𝔭T : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) [𝔭T.IsMaximal]
    (h𝔭T : 𝔭T.IsPrime)
    (h𝔭T0 : 𝔭T ≠ ⊥) (w : (↥M)ˣ)
    (hw : ∀ 𝔓 : 𝔭T.primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)),
      BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓.1
        (BSD_unitRestrictScalars_Q w) = 0) :
    BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭T
        (Units.mk0 (BSD_normOf_Q M (w : ↥M))
          (BSD_normOf_ne_zero_Q M (w : ↥M)
            (Units.ne_zero w))) = 0 := by
  rw [BSD_valuationFracOf_normOf_Q 𝔭T h𝔭T h𝔭T0 w]
  apply Finset.sum_eq_zero
  intro 𝔓 h𝔓
  rw [IsDedekindDomain.mem_primesOverFinset_iff h𝔭T0] at h𝔓
  rw [hw ⟨𝔓, h𝔓⟩, mul_zero]

/-- The fixed-extension norm of `w` is the quotient
    of the integer norms of any presentation of
    `w`. -/
theorem BSD_normOf_eq_intNorm_div_Q
    (w : (↥M)ˣ) {z₀ b₀ : BSD_OLOf_Q (M.restrictScalars ℚ)}
    (hz₀ : z₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (hrep : (BSD_unitRestrictScalars_Q w
        : ↥(M.restrictScalars ℚ))
      = (z₀ : ↥(M.restrictScalars ℚ))
        / (b₀ : ↥(M.restrictScalars ℚ))) :
    BSD_normOf_Q M (w : ↥M)
      = ((Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀
          : BSD_OLOf_Q BSD_Lfield_Q) : ↥BSD_Lfield_Q)
        / ((Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀
          : BSD_OLOf_Q BSD_Lfield_Q) : ↥BSD_Lfield_Q) := by
  set z₀M : ↥M := ((z₀ : ↥(M.restrictScalars ℚ)) : ↥M)
    with hz₀Mdef
  set b₀M : ↥M := ((b₀ : ↥(M.restrictScalars ℚ)) : ↥M)
    with hb₀Mdef
  have hz₀M0 : z₀M ≠ 0 := BSD_OLOf_coe_ne_zero_Q _ hz₀
  have hb₀M0 : b₀M ≠ 0 := BSD_OLOf_coe_ne_zero_Q _ hb₀
  have hnormz : ((Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀
      : BSD_OLOf_Q BSD_Lfield_Q) : ↥BSD_Lfield_Q)
      = BSD_normOf_Q M z₀M :=
    BSD_intNorm_coe_eq_normOf_Q z₀
  have hnormb : ((Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀
      : BSD_OLOf_Q BSD_Lfield_Q) : ↥BSD_Lfield_Q)
      = BSD_normOf_Q M b₀M :=
    BSD_intNorm_coe_eq_normOf_Q b₀
  have hnormw : BSD_normOf_Q M (w : ↥M)
      = BSD_normOf_Q M (z₀M / b₀M) := by
    have hdiv : ((z₀ : ↥(M.restrictScalars ℚ))
        / (b₀ : ↥(M.restrictScalars ℚ))) = z₀M / b₀M :=
      rfl
    show BSD_normOf_Q M
        ((BSD_unitRestrictScalars_Q w
          : ↥(M.restrictScalars ℚ)))
      = BSD_normOf_Q M (z₀M / b₀M)
    rw [hrep, hdiv]
  rw [hnormw, div_eq_mul_inv, BSD_normOf_mul_Q,
    BSD_normOf_inv_elem_Q _ b₀M hb₀M0,
    ← hnormz, ← hnormb, div_eq_mul_inv]

/-- The integer norm of an element avoiding every
    prime above `𝔭T` avoids `𝔭T`. -/
theorem BSD_intNorm_not_mem_of_forall_not_mem_Q
    (𝔭T : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) [𝔭T.IsMaximal]
    (h𝔭T : 𝔭T.IsPrime)
    (h𝔭T0 : 𝔭T ≠ ⊥)
    {x : BSD_OLOf_Q (M.restrictScalars ℚ)} (hx : x ≠ 0)
    (hxT : ∀ 𝔓 : 𝔭T.primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)), x ∉ 𝔓.1) :
    Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) x ∉ 𝔭T := by
  set xM : ↥M := ((x : ↥(M.restrictScalars ℚ)) : ↥M)
    with hxMdef
  have hxM0 : xM ≠ 0 := BSD_OLOf_coe_ne_zero_Q _ hx
  have hnx : Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
      (BSD_OLOf_Q (M.restrictScalars ℚ)) x ≠ 0 :=
    BSD_intNorm_ne_zero_Q hx
  have hone : ∀ 𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)),
      factorization (Ideal.span
        {(1 : BSD_OLOf_Q (M.restrictScalars ℚ))}) 𝔓 = 0 := by
    intro 𝔓
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top,
      factorization_eq_count,
      UniqueFactorizationMonoid.normalizedFactors_one]
    simp
  have hvalx : BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭T
      (Units.mk0 (BSD_normOf_Q M xM)
        (BSD_normOf_ne_zero_Q M xM hxM0)) = 0 := by
    have hsum : (∑ 𝔓 ∈ IsDedekindDomain.primesOverFinset 𝔭T
          (BSD_OLOf_Q (M.restrictScalars ℚ)),
        (𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) : ℤ)
          * BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
              (BSD_unitRestrictScalars_Q
                (Units.mk0 xM hxM0))) = 0 := by
      apply Finset.sum_eq_zero
      intro 𝔓 h𝔓
      rw [IsDedekindDomain.mem_primesOverFinset_iff h𝔭T0]
        at h𝔓
      have h𝔓prime : 𝔓.IsPrime :=
        (⟨𝔓, h𝔓⟩ : 𝔭T.primesOver
          (BSD_OLOf_Q (M.restrictScalars ℚ))).2.1
      have h𝔓0 : 𝔓 ≠ ⊥ :=
        Ideal.ne_bot_of_mem_primesOver h𝔭T0 h𝔓
      have hfx : factorization (Ideal.span {x}) 𝔓 = 0 := by
        by_contra hne
        exact hxT ⟨𝔓, h𝔓⟩
          ((BSD_factorization_span_singleton_pos_iff_Q
            h𝔓prime h𝔓0 hx).mp (Nat.pos_of_ne_zero hne))
      have hval : BSD_valuationFracOf_Q (M.restrictScalars ℚ)
          𝔓 (BSD_unitRestrictScalars_Q
            (Units.mk0 xM hxM0)) = 0 := by
        rw [BSD_valuationFracOf_spec_Q (M.restrictScalars ℚ) 𝔓
          (z₁ := x)
          (z₂ := (1 : BSD_OLOf_Q (M.restrictScalars ℚ)))
          (one_ne_zero)
          (by rw [show ((BSD_unitRestrictScalars_Q
                (Units.mk0 xM hxM0)
              : (↥(M.restrictScalars ℚ))ˣ)
              : ↥(M.restrictScalars ℚ))
              = ((x : BSD_OLOf_Q (M.restrictScalars ℚ))
                : ↥(M.restrictScalars ℚ)) from rfl]; simp),
          hfx, hone 𝔓]
        simp
      rw [hval, mul_zero]
    have hb2 := BSD_valuationFracOf_normOf_Q 𝔭T h𝔭T
      h𝔭T0 (Units.mk0 xM hxM0)
    rw [hsum] at hb2
    exact hb2
  intro hmem
  have hspec := BSD_valuationFracOf_spec_Q BSD_Lfield_Q 𝔭T
    (z₁ := Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
      (BSD_OLOf_Q (M.restrictScalars ℚ)) x)
    (z₂ := (1 : BSD_OLOf_Q BSD_Lfield_Q))
    (u := Units.mk0 (BSD_normOf_Q M xM)
      (BSD_normOf_ne_zero_Q M xM hxM0))
    (one_ne_zero)
    (by
      have h1 : ((Units.mk0 (BSD_normOf_Q M xM)
            (BSD_normOf_ne_zero_Q M xM hxM0)
          : (↥BSD_Lfield_Q)ˣ) : ↥BSD_Lfield_Q)
          = BSD_normOf_Q M xM := rfl
      rw [h1, ← BSD_intNorm_coe_eq_normOf_Q x]
      simp)
  rw [hvalx] at hspec
  have honeT : factorization (Ideal.span
      {(1 : BSD_OLOf_Q BSD_Lfield_Q)}) 𝔭T = 0 := by
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top,
      factorization_eq_count,
      UniqueFactorizationMonoid.normalizedFactors_one]
    simp
  rw [honeT] at hspec
  have hpos : 0 < factorization (Ideal.span
      {Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) x}) 𝔭T :=
    (BSD_factorization_span_singleton_pos_iff_Q
      h𝔭T h𝔭T0 hnx).mpr hmem
  have hcast : (factorization (Ideal.span
      {Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) x}) 𝔭T : ℤ)
      = 0 := by omega
  have hfac : factorization (Ideal.span
      {Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) x}) 𝔭T
      = 0 := by exact_mod_cast hcast
  exact hpos.ne' hfac

/-- **Component (a) assembled**: the base unit part
    of the norm unit of a fibre unit is the ratio of
    the residues of the integer norms of any
    presentation of the fibre unit. -/
theorem BSD_unitPartBase_normOf_Q
    (𝔭T : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) [𝔭T.IsMaximal]
    (h𝔭T : 𝔭T.IsPrime) (h𝔭T0 : 𝔭T ≠ ⊥)
    (πF : (↥BSD_Lfield_Q)ˣ)
    (hπF : BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭T πF = 1)
    (w : (↥M)ˣ)
    (hw : ∀ 𝔓 : 𝔭T.primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)),
      BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓.1
        (BSD_unitRestrictScalars_Q w) = 0)
    {z₀ b₀ : BSD_OLOf_Q (M.restrictScalars ℚ)}
    (hz₀ : z₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (hz₀T : ∀ 𝔓 : 𝔭T.primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)), z₀ ∉ 𝔓.1)
    (hb₀T : ∀ 𝔓 : 𝔭T.primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)), b₀ ∉ 𝔓.1)
    (hrep : (BSD_unitRestrictScalars_Q w
        : ↥(M.restrictScalars ℚ))
      = (z₀ : ↥(M.restrictScalars ℚ))
        / (b₀ : ↥(M.restrictScalars ℚ))) :
    BSD_unitPartBase_Q 𝔭T h𝔭T h𝔭T0 πF hπF
        (Units.mk0 (BSD_normOf_Q M (w : ↥M))
          (BSD_normOf_ne_zero_Q M (w : ↥M)
            (Units.ne_zero w)))
      = Ideal.Quotient.mk 𝔭T
          (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀)
        / Ideal.Quotient.mk 𝔭T
          (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀) := by
  apply BSD_unitPartBase_eq_of_rep_Q 𝔭T h𝔭T h𝔭T0 πF hπF _
    (BSD_intNorm_ne_zero_Q hz₀) (BSD_intNorm_ne_zero_Q hb₀)
    (BSD_intNorm_not_mem_of_forall_not_mem_Q 𝔭T h𝔭T h𝔭T0
      hz₀ hz₀T)
    (BSD_intNorm_not_mem_of_forall_not_mem_Q 𝔭T h𝔭T h𝔭T0
      hb₀ hb₀T)
  have hval := BSD_valuationFracOf_normUnit_eq_zero_Q 𝔭T
    h𝔭T h𝔭T0 w hw
  have hadj : BSD_unitAdjustBase_Q 𝔭T πF
        (Units.mk0 (BSD_normOf_Q M (w : ↥M))
          (BSD_normOf_ne_zero_Q M (w : ↥M)
            (Units.ne_zero w)))
      = Units.mk0 (BSD_normOf_Q M (w : ↥M))
          (BSD_normOf_ne_zero_Q M (w : ↥M)
            (Units.ne_zero w)) := by
    rw [BSD_unitAdjustBase_Q, hval]
    simp
  rw [hadj]
  show BSD_normOf_Q M (w : ↥M) = _
  exact BSD_normOf_eq_intNorm_div_Q w hz₀ hb₀ hrep

end JNormPresent

end Towers.BSD
