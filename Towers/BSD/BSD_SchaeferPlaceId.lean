import Towers.BSD.BSD_KolyvaginGrounding
import Towers.BSD.BSD_SchaeferSUnitPrimes
import Towers.BSD.BSD_SchaeferEmbedding

namespace Towers.BSD

/-! # (γ-0): place identification

The contraction of a finite place of ℚ̄ (a prime of
`BSD_IntClosureQ`) to the Schaefer field `L`, along the
canonical hom `𝓞_L →+* BSD_IntClosureQ` induced by the
chosen embedding `ι₀ : L →ₐ[ℚ] ℚ̄`. The contraction is
prime; a place above a rational prime `ℓ` contracts to
a prime of `𝓞_L` above `ℓ`; and every nonzero prime of
`𝓞_L` is the contraction of some place (lying over, for
the integral extension `𝓞_L → IntClosureQ`).

Shared by all (γ) places. Model-internal. No
finiteness / Sel² = 0 / Ш[2] = 0 claim. -/

/-- The canonical ring hom `𝓞_L →+* IntClosureQ`
    induced by the chosen embedding `ι₀`. -/
noncomputable def BSD_OLtoIntClosure_Q :
    BSD_SchaeferOL_Q →+* BSD_IntClosureQ where
  toFun := fun x => ⟨BSD_schaeferEmb0_Q x.1, by
    have hx : IsIntegral ℤ (x.1 : BSD_SchaeferL_Q) := x.2
    exact (isIntegral_algHom_iff
      BSD_schaeferEmb0_Q.toRingHom.toIntAlgHom
      BSD_schaeferEmb0_Q.injective).mpr hx⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
  map_add' := fun x y => Subtype.ext (map_add _ _ _)

/-- The hom `𝓞_L →+* IntClosureQ` applies as `ι₀` on
    elements. -/
theorem BSD_OLtoIntClosure_apply_Q (x : BSD_SchaeferOL_Q) :
    (BSD_OLtoIntClosure_Q x : BSD_KbarQ)
      = BSD_schaeferEmb0_Q (x : BSD_SchaeferL_Q) :=
  rfl

/-- The hom `𝓞_L →+* IntClosureQ` is injective. -/
theorem BSD_OLtoIntClosure_injective_Q :
    Function.Injective BSD_OLtoIntClosure_Q := by
  intro x y h
  have h1 : BSD_schaeferEmb0_Q (x : BSD_SchaeferL_Q)
      = BSD_schaeferEmb0_Q (y : BSD_SchaeferL_Q) :=
    congrArg Subtype.val h
  exact Subtype.ext (BSD_schaeferEmb0_Q.injective h1)

/-- The hom sends an integer cast to the integer cast. -/
theorem BSD_OLtoIntClosure_intCast_Q (n : ℤ) :
    BSD_OLtoIntClosure_Q (n : BSD_SchaeferOL_Q)
      = (n : BSD_IntClosureQ) :=
  map_intCast BSD_OLtoIntClosure_Q n

/-- The `𝓞_L`-algebra structure on `IntClosureQ`
    given by the canonical hom (file-local). -/
noncomputable local instance BSD_OLAlgebraIntClosure_Q :
    Algebra BSD_SchaeferOL_Q BSD_IntClosureQ :=
  BSD_OLtoIntClosure_Q.toAlgebra

/-- **The contraction to `L`**: a finite place of ℚ̄
    contracts along `𝓞_L →+* IntClosureQ` to an ideal
    of `𝓞_L`. -/
noncomputable def BSD_contractToL_Q (𝔮 : BSD_PlaceQ) :
    Ideal BSD_SchaeferOL_Q :=
  Ideal.comap BSD_OLtoIntClosure_Q 𝔮.1

/-- The contraction of a place is prime. -/
theorem BSD_contractToL_isPrime_Q (𝔮 : BSD_PlaceQ) :
    (BSD_contractToL_Q 𝔮).IsPrime := by
  haveI : 𝔮.1.IsPrime := 𝔮.2.1
  show (Ideal.comap BSD_OLtoIntClosure_Q 𝔮.1).IsPrime
  exact inferInstance

/-- A place above the rational prime `ℓ` contracts to
    a prime of `𝓞_L` above `ℓ`: if `(ℓ : IntClosureQ)`
    lies in `𝔮`, then `(ℓ : 𝓞_L)` lies in the
    contraction. -/
theorem BSD_mem_contractToL_of_mem_Q (𝔮 : BSD_PlaceQ)
    (n : ℤ) (hn : (n : BSD_IntClosureQ) ∈ 𝔮.1) :
    (n : BSD_SchaeferOL_Q) ∈ BSD_contractToL_Q 𝔮 := by
  rw [BSD_contractToL_Q, Ideal.mem_comap,
    BSD_OLtoIntClosure_intCast_Q]
  exact hn

/-- The `𝓞_L`-algebra on `IntClosureQ` from the
    canonical hom is integral: every element of
    `IntClosureQ` is integral over `𝓞_L` (it is
    integral over `ℤ`, and integrality ascends the
    tower `ℤ → 𝓞_L → IntClosureQ`). -/
theorem BSD_isIntegral_OLtoIntClosure_Q
    (x : BSD_IntClosureQ) :
    IsIntegral BSD_SchaeferOL_Q x := by
  obtain ⟨p, hpm, hp0⟩ : IsIntegral ℤ (x : BSD_KbarQ) := x.2
  refine ⟨p.map (algebraMap ℤ BSD_SchaeferOL_Q),
    hpm.map _, ?_⟩
  -- the coercion `IntClosureQ → ℚ̄` as a bare ring hom
  let g : BSD_IntClosureQ →+* BSD_KbarQ :=
    { toFun := Subtype.val, map_one' := rfl,
      map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  -- the composite `𝓞_L → ℚ̄`, `y ↦ ι₀(y)`
  let φ : BSD_SchaeferOL_Q →+* BSD_KbarQ :=
    { toFun := fun y => BSD_schaeferEmb0_Q
        (y : BSD_SchaeferL_Q),
      map_one' := map_one _, map_zero' := map_zero _,
      map_mul' := fun a b => map_mul _ _ _,
      map_add' := fun a b => map_add _ _ _ }
  have hcomp : g.comp (algebraMap BSD_SchaeferOL_Q
      BSD_IntClosureQ) = φ := by
    apply RingHom.ext
    intro y
    show (BSD_OLtoIntClosure_Q y : BSD_KbarQ)
      = BSD_schaeferEmb0_Q (y : BSD_SchaeferL_Q)
    rfl
  have key : g (Polynomial.aeval x
      (p.map (algebraMap ℤ BSD_SchaeferOL_Q))) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂,
      hcomp, Polynomial.eval₂_map]
    have hcompZ : φ.comp (algebraMap ℤ
        BSD_SchaeferOL_Q) = algebraMap ℤ BSD_KbarQ :=
      RingHom.ext_int _ _
    rw [hcompZ]
    show Polynomial.eval₂ (algebraMap ℤ BSD_KbarQ)
      (x : BSD_KbarQ) p = 0
    rw [← Polynomial.aeval_def]
    exact hp0
  exact Subtype.ext key

/-- **Lying over**: every nonzero prime of `𝓞_L` is
    the contraction of a finite place of ℚ̄. -/
theorem BSD_exists_place_over_Q
    (𝔓 : Ideal BSD_SchaeferOL_Q) [𝔓.IsPrime]
    (h𝔓 : 𝔓 ≠ ⊥) :
    ∃ 𝔮 : BSD_PlaceQ, BSD_contractToL_Q 𝔮 = 𝔓 := by
  haveI : Algebra.IsIntegral BSD_SchaeferOL_Q
      BSD_IntClosureQ :=
    ⟨BSD_isIntegral_OLtoIntClosure_Q⟩
  have hinj : Function.Injective
      (algebraMap BSD_SchaeferOL_Q BSD_IntClosureQ) :=
    BSD_OLtoIntClosure_injective_Q
  have hker : RingHom.ker (algebraMap BSD_SchaeferOL_Q
      BSD_IntClosureQ) ≤ 𝔓 := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨Q, hQprime, hQunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      𝔓 hker
  have hQ0 : Q ≠ ⊥ := by
    intro hQ
    apply h𝔓
    rw [← hQunder, hQ]
    show Ideal.comap (algebraMap BSD_SchaeferOL_Q
      BSD_IntClosureQ) ⊥ = ⊥
    exact Ideal.comap_bot_of_injective _ hinj
  exact ⟨⟨Q, hQprime, hQ0⟩, hQunder⟩

/-- A place of ℚ̄ above the prime `𝔭₁₃ₐ` of `L`
    (existence, from lying over). -/
theorem BSD_exists_place_over_pi13aO_Q :
    ∃ 𝔮 : BSD_PlaceQ, BSD_contractToL_Q 𝔮
      = Ideal.span {BSD_SchaeferPi13aO_Q} := by
  haveI := BSD_SchaeferPi13aO_prime_Q
  apply BSD_exists_place_over_Q
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact BSD_SchaeferPi13aO_ne_zero_Q

/-- A place of ℚ̄ above `𝔭₁₁ₐ`. -/
theorem BSD_exists_place_over_pi11aO_Q :
    ∃ 𝔮 : BSD_PlaceQ, BSD_contractToL_Q 𝔮
      = Ideal.span {BSD_SchaeferPi11aO_Q} := by
  haveI := BSD_SchaeferPi11aO_prime_Q
  apply BSD_exists_place_over_Q
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact BSD_SchaeferPi11aO_ne_zero_Q

/-- A place of ℚ̄ above `𝔭₁₁ᵦ`. -/
theorem BSD_exists_place_over_pi11bO_Q :
    ∃ 𝔮 : BSD_PlaceQ, BSD_contractToL_Q 𝔮
      = Ideal.span {BSD_SchaeferPi11bO_Q} := by
  haveI := BSD_SchaeferPi11bO_prime_Q
  apply BSD_exists_place_over_Q
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact BSD_SchaeferPi11bO_ne_zero_Q

/-- A place of ℚ̄ above `𝔭₂`. -/
theorem BSD_exists_place_over_pi2O_Q :
    ∃ 𝔮 : BSD_PlaceQ, BSD_contractToL_Q 𝔮
      = Ideal.span {BSD_SchaeferPi2O_Q} := by
  haveI := BSD_SchaeferPi2O_prime_Q
  apply BSD_exists_place_over_Q
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact BSD_SchaeferPi2O_ne_zero_Q

/-- A place of ℚ̄ above `𝔭₁₃ᵦ`. -/
theorem BSD_exists_place_over_pi13bO_Q :
    ∃ 𝔮 : BSD_PlaceQ, BSD_contractToL_Q 𝔮
      = Ideal.span {BSD_SchaeferPi13bO_Q} := by
  haveI := BSD_SchaeferPi13bO_prime_Q
  apply BSD_exists_place_over_Q
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact BSD_SchaeferPi13bO_ne_zero_Q

end Towers.BSD
