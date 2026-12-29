import Towers.BSD.BSD_SchaeferJNormQuotLoc
import Towers.BSD.BSD_SchaeferJFiltration
import Towers.BSD.BSD_SchaeferGammaTransfer

/-!
# G3 assembly: the leg-of-norm brick (J glue)

The assembly of component J: the landed transport theorem
`BSD_legPin_transferNormOf_Q` (G3 machinery) is composed with
components (a) `BSD_SchaeferJNormPresent`, (c)
`BSD_SchaeferJCRT`, (d) `BSD_SchaeferJFiltration` and the
norm–quotient compatibility bridge (b) `BSD_norm_quotient_map_compat_Q`
to prove the leg-of-norm identity in its banked exact forms:

* `BSD_legPin_normOf_Q` — the general norm form over a finite
  subextension `M` of `ℚ̄` over `L`, with the ramification-index
  weight on the leg term and the ω-term (the pinned leg of the
  readback of the isolated uniformizer itself) both present;
* `BSD_legPin_transferComp_Q` — the consumer instance at the
  compositum transfer, `M = L⟮z⟯` the adjoin field of the
  representative.

The per-element core is `BSD_chi_intNorm_eq_sum_Q`: the quadratic
character of the residue of an integer norm is the
ramification-weighted sum of the characters of the residues at
the primes above.

Hypothesis-free arithmetic: no `SUnitGen`, no (hγ), no
(A10)-at-cut, no (BRIDGE) is consumed anywhere in this file.
-/

set_option maxHeartbeats 12800000

namespace Towers.BSD

open scoped Classical

/-- The house finiteness of the embedded field over `ℚ`, as a
    file-local instance (several landed J lemmas carry it as an
    instance argument). -/
noncomputable local instance : FiniteDimensional ℚ ↥BSD_Lfield_Q :=
  BSD_LfieldEquiv_Q.toLinearEquiv.finiteDimensional

/-- The quadratic character of a quotient is the sum of the
    characters: `a / b` and `a * b` differ by the square `b⁻¹ ^ 2`
    up to the square `b ^ 2`. -/
theorem BSD_chi_div_Q {F : Type} [Field F] [Fintype F]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    BSD_chi_Q (a / b) = BSD_chi_Q a + BSD_chi_Q b := by
  have hsq : IsSquare (a / b) ↔ IsSquare (a * b) := by
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s * b, ?_⟩
      have ha' : a = (s * s) * b := (div_eq_iff hb).mp hs
      rw [ha']; ring
    · rintro ⟨s, hs⟩
      refine ⟨s * b⁻¹, ?_⟩
      rw [div_eq_iff hb]
      have h2 : a = s * s * b⁻¹ := (eq_mul_inv_iff_mul_eq₀ hb).mpr hs
      rw [h2]
      field_simp
  have h1 : BSD_chi_Q (a / b) = BSD_chi_Q (a * b) := by
    unfold BSD_chi_Q
    rw [hsq]
  rw [h1, BSD_chi_mul_Q ha hb]

/-- The quadratic character of a finite product in a finite field
    is the sum of the characters. -/
theorem BSD_chi_prod_Q {F : Type} [Field F] [Fintype F]
    {ι : Type*} (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    BSD_chi_Q (∏ i ∈ s, f i) = ∑ i ∈ s, BSD_chi_Q (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [BSD_chi_Q]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,
      BSD_chi_mul_Q (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr
          (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

/-- The pinned leg of the trivial class is `0`. -/
theorem BSD_legPin_one_Q (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1) :
    BSD_legPin_Q 𝔮 π hπ 1 = 0 := by
  have h := BSD_legPin_mul_Q 𝔮 π hπ 1 1
  rw [mul_one] at h
  exact add_eq_left.mp h.symm

/-- The pinned leg of an inverse class equals the pinned leg:
    in `ZMod 2` the additive inverse is the identity. -/
theorem BSD_legPin_inv_Q (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_legPin_Q 𝔮 π hπ a⁻¹ = BSD_legPin_Q 𝔮 π hπ a := by
  have hxx : ∀ x : ZMod 2, x + x = 0 := by decide
  have h := BSD_legPin_mul_Q 𝔮 π hπ a a⁻¹
  rw [mul_inv_cancel, BSD_legPin_one_Q] at h
  have h2 : BSD_legPin_Q 𝔮 π hπ a + BSD_legPin_Q 𝔮 π hπ a = 0 :=
    hxx _
  linear_combination -h - h2

/-- The pinned leg of an integral power is the exponent, read in
    `ZMod 2`, times the pinned leg. -/
theorem BSD_legPin_zpow_Q (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) (k : ℤ) :
    BSD_legPin_Q 𝔮 π hπ (a ^ k)
      = (k : ZMod 2) * BSD_legPin_Q 𝔮 π hπ a := by
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  have hnat : ∀ n : ℕ, BSD_legPin_Q 𝔮 π hπ (a ^ (n : ℤ))
      = ((n : ℤ) : ZMod 2) * BSD_legPin_Q 𝔮 π hπ a := by
    intro n
    induction n with
    | zero => simp [BSD_legPin_one_Q]
    | succ n ih =>
      have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by
        exact_mod_cast (Nat.cast_add_one n)
      rw [hcast, zpow_add_one, BSD_legPin_mul_Q, ih]
      push_cast
      ring
  rcases k with n | n
  · exact hnat n
  · have hcast : ((Int.negSucc n : ℤ) : ZMod 2)
        = ((n + 1 : ℕ) : ZMod 2) := by
      have h1 : ((Int.negSucc n : ℤ) : ZMod 2)
          = -(((n + 1 : ℕ) : ZMod 2)) := by
        push_cast [Int.negSucc_eq]
        ring
      rw [h1, hneg]
    rw [zpow_negSucc, ← zpow_natCast, BSD_legPin_inv_Q, hnat, hcast]
    push_cast
    ring

/-- The pinned leg of a finite product of classes is the sum of
    the pinned legs. -/
theorem BSD_legPin_prod_Q (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    {ι : Type*} (s : Finset ι) (g : ι → BSD_SchaeferSqClasses_Q) :
    BSD_legPin_Q 𝔮 π hπ (∏ i ∈ s, g i)
      = ∑ i ∈ s, BSD_legPin_Q 𝔮 π hπ (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [BSD_legPin_one_Q]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, BSD_legPin_mul_Q, ih,
      Finset.sum_insert ha]

/-- The class projection commutes with integral powers: it is
    the quotient group homomorphism applied. -/
theorem BSD_SchaeferClassOf_zpow_Q (u : BSD_SchaeferL_Qˣ)
    (k : ℤ) :
    BSD_SchaeferClassOf_Q (u ^ k) = (BSD_SchaeferClassOf_Q u) ^ k :=
  map_zpow (QuotientGroup.mk' BSD_SchaeferSqSub_Q) u k

/-- The class projection commutes with finite products. -/
theorem BSD_SchaeferClassOf_prod_Q {ι : Type*} (s : Finset ι)
    (g : ι → BSD_SchaeferL_Qˣ) :
    BSD_SchaeferClassOf_Q (∏ i ∈ s, g i)
      = ∏ i ∈ s, BSD_SchaeferClassOf_Q (g i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact (BSD_SchaeferClassOf_eq_one_iff_Q 1).mpr (one_mem _)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, BSD_SchaeferClassOf_mul_Q, ih,
      Finset.prod_insert ha]

/-- The transfer of the trivial unit is trivial. -/
theorem BSD_transferNormOf_one_Q
    (M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ)
    [FiniteDimensional ↥BSD_Lfield_Q ↥M] :
    BSD_transferNormOf_Q M 1 = 1 := by
  apply Units.ext
  rw [BSD_transferNormOf_val_Q, Units.val_one, BSD_normOf_one_Q,
    map_one, Units.val_one]

/-- The transfer commutes with finite products. -/
theorem BSD_transferNormOf_prod_Q
    (M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ)
    [FiniteDimensional ↥BSD_Lfield_Q ↥M]
    {ι : Type*} (s : Finset ι) (g : ι → (↥M)ˣ) :
    BSD_transferNormOf_Q M (∏ i ∈ s, g i)
      = ∏ i ∈ s, BSD_transferNormOf_Q M (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [BSD_transferNormOf_one_Q]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, BSD_transferNormOf_mul_Q, ih,
      Finset.prod_insert ha]

section G3AssemblyM

variable {M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
  [FiniteDimensional ↥BSD_Lfield_Q ↥M]
  [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)]

/-- The leg of the trivial unit is `0`: its unit part is `1`. -/
theorem BSD_legOf_one_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1) :
    BSD_legOf_Q 𝔓 h𝔓 h𝔓0 π hπ 1 = 0 := by
  have hup : BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ 1 = 1 := by
    have h := BSD_unitPartOf_eq_mk_of_val_zero_Q 𝔓 h𝔓 h𝔓0 π hπ 1
      (x := (1 : BSD_OLOf_Q (M.restrictScalars ℚ))) one_ne_zero
      rfl (by
        show BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓 1 = 0
        exact BSD_valuationFracOf_one_Q _ 𝔓)
    rwa [map_one] at h
  haveI : 𝔓.IsMaximal :=
    IsDedekindDomain.HeightOneSpectrum.isMaximal ⟨𝔓, h𝔓, h𝔓0⟩
  show BSD_chi_Q (BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ 1) = 0
  rw [hup]
  simp [BSD_chi_Q]

/-- The leg of an inverse unit equals the leg: in `ZMod 2` the
    additive inverse is the identity. -/
theorem BSD_legOf_inv_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1) (u : (↥M)ˣ) :
    BSD_legOf_Q 𝔓 h𝔓 h𝔓0 π hπ u⁻¹
      = BSD_legOf_Q 𝔓 h𝔓 h𝔓0 π hπ u := by
  have hxx : ∀ x : ZMod 2, x + x = 0 := by decide
  have h := BSD_legOf_mul_Q 𝔓 h𝔓 h𝔓0 π hπ u u⁻¹
  rw [mul_inv_cancel, BSD_legOf_one_Q] at h
  have h2 : BSD_legOf_Q 𝔓 h𝔓 h𝔓0 π hπ u
      + BSD_legOf_Q 𝔓 h𝔓 h𝔓0 π hπ u = 0 := hxx _
  linear_combination -h - h2

/-- The leg of an integral power is the exponent, read in
    `ZMod 2`, times the leg. -/
theorem BSD_legOf_zpow_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1) (u : (↥M)ˣ) (k : ℤ) :
    BSD_legOf_Q 𝔓 h𝔓 h𝔓0 π hπ (u ^ k)
      = (k : ZMod 2) * BSD_legOf_Q 𝔓 h𝔓 h𝔓0 π hπ u := by
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  have hnat : ∀ n : ℕ, BSD_legOf_Q 𝔓 h𝔓 h𝔓0 π hπ (u ^ (n : ℤ))
      = ((n : ℤ) : ZMod 2) * BSD_legOf_Q 𝔓 h𝔓 h𝔓0 π hπ u := by
    intro n
    induction n with
    | zero => simp [BSD_legOf_one_Q]
    | succ n ih =>
      have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by
        exact_mod_cast (Nat.cast_add_one n)
      rw [hcast, zpow_add_one, BSD_legOf_mul_Q, ih]
      push_cast
      ring
  rcases k with n | n
  · exact hnat n
  · have hcast : ((Int.negSucc n : ℤ) : ZMod 2)
        = ((n + 1 : ℕ) : ZMod 2) := by
      have h1 : ((Int.negSucc n : ℤ) : ZMod 2)
          = -(((n + 1 : ℕ) : ZMod 2)) := by
        push_cast [Int.negSucc_eq]
        ring
      rw [h1, hneg]
    rw [zpow_negSucc, ← zpow_natCast, BSD_legOf_inv_Q, hnat, hcast]
    push_cast
    ring

/-- The leg of a finite product of units is the sum of the
    legs. -/
theorem BSD_legOf_prod_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1)
    {ι : Type*} (s : Finset ι) (g : ι → (↥M)ˣ) :
    BSD_legOf_Q 𝔓 h𝔓 h𝔓0 π hπ (∏ i ∈ s, g i)
      = ∑ i ∈ s, BSD_legOf_Q 𝔓 h𝔓 h𝔓0 π hπ (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [BSD_legOf_one_Q]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, BSD_legOf_mul_Q, ih,
      Finset.sum_insert ha]

/-- The fractional valuation of a finite product of units is
    the sum of the valuations. -/
theorem BSD_valuationFracOf_prod_units_Q
    {N : IntermediateField ℚ BSD_KbarQ} [FiniteDimensional ℚ ↥N]
    (𝔓 : Ideal (BSD_OLOf_Q N)) {ι : Type*} (s : Finset ι)
    (g : ι → (↥N)ˣ) :
    BSD_valuationFracOf_Q N 𝔓 (∏ i ∈ s, g i)
      = ∑ i ∈ s, BSD_valuationFracOf_Q N 𝔓 (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [BSD_valuationFracOf_one_Q]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, BSD_valuationFracOf_mul_Q, ih,
      Finset.sum_insert ha]

/-- **Per-element core of the assembly**: the quadratic
    character of the residue of an integer norm is the
    ramification-weighted sum, over the primes above `𝔭T`, of
    the characters of the residues.  Composes (b) (the
    norm–quotient compatibility), (c) (the CRT product split)
    and (d) (the prime-power filtration step). -/
theorem BSD_chi_intNorm_eq_sum_Q
    (𝔭T : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) [𝔭T.IsPrime]
    [𝔭T.IsMaximal] (h𝔭T : 𝔭T.IsPrime) (h𝔭T0 : 𝔭T ≠ ⊥)
    [Fintype (𝔭T.primesOver (BSD_OLOf_Q (M.restrictScalars ℚ)))]
    (x : BSD_OLOf_Q (M.restrictScalars ℚ))
    (hx : ∀ 𝔓 : 𝔭T.primesOver (BSD_OLOf_Q (M.restrictScalars ℚ)),
      x ∉ 𝔓.1) :
    BSD_chi_Q (Ideal.Quotient.mk 𝔭T
        (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)) x))
      = ∑ 𝔓 : 𝔭T.primesOver (BSD_OLOf_Q (M.restrictScalars ℚ)),
        (𝔓.1.ramificationIdx (BSD_OLOf_Q BSD_Lfield_Q) : ZMod 2)
          * BSD_chi_Q (Ideal.Quotient.mk 𝔓.1 x) := by
  classical
  haveI : Finite (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T) :=
    Ring.HasFiniteQuotients.finiteQuotient h𝔭T0
  haveI : Fintype (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T) :=
    Fintype.ofFinite _
  rw [BSD_norm_quotient_map_compat_Q 𝔭T h𝔭T0 x,
    BSD_norm_quotient_map_eq_prod_pow_Q 𝔭T h𝔭T h𝔭T0 x,
    BSD_chi_prod_Q]
  · apply Finset.sum_congr rfl
    intro 𝔓 _
    have h𝔓0 : 𝔓.1 ≠ ⊥ :=
      Ideal.ne_bot_of_mem_primesOver h𝔭T0 𝔓.2
    haveI : 𝔓.1.IsMaximal :=
      IsDedekindDomain.HeightOneSpectrum.isMaximal ⟨𝔓.1, 𝔓.2.1, h𝔓0⟩
    have he : 1 ≤ 𝔓.1.ramificationIdx
        (BSD_OLOf_Q BSD_Lfield_Q) := by
      haveI : 𝔓.1.IsPrime := 𝔓.2.1
      exact Ideal.ramificationIdx_pos _ 𝔓.1
    have hJe := BSD_map_le_prime_pow_Q 𝔭T h𝔭T0 𝔓
    have hJ1 : 𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓.1 := by
      rw [Ideal.map_le_iff_le_comap]
      exact 𝔓.2.2.over.le
    exact BSD_chi_norm_quotient_prime_pow_Q 𝔭T h𝔭T h𝔭T0 𝔓.1
      𝔓.2.1 h𝔓0 (hx 𝔓) he hJe hJ1
  · intro 𝔓 _
    have h𝔓0 : 𝔓.1 ≠ ⊥ :=
      Ideal.ne_bot_of_mem_primesOver h𝔭T0 𝔓.2
    haveI : 𝔓.1.IsMaximal :=
      IsDedekindDomain.HeightOneSpectrum.isMaximal ⟨𝔓.1, 𝔓.2.1, h𝔓0⟩
    have he : 1 ≤ 𝔓.1.ramificationIdx
        (BSD_OLOf_Q BSD_Lfield_Q) := by
      haveI : 𝔓.1.IsPrime := 𝔓.2.1
      exact Ideal.ramificationIdx_pos _ 𝔓.1
    have hJe := BSD_map_le_prime_pow_Q 𝔭T h𝔭T0 𝔓
    have hJ1 : 𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓.1 := by
      rw [Ideal.map_le_iff_le_comap]
      exact 𝔓.2.2.over.le
    rw [BSD_norm_quotient_prime_pow_Q 𝔭T h𝔭T h𝔭T0 𝔓.1 𝔓.2.1
      h𝔓0 x he hJe hJ1]
    apply pow_ne_zero
    have hmk : Ideal.Quotient.mk 𝔓.1 x ≠ 0 := by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact hx 𝔓
    intro h
    have h1 : @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓.1) _ _
        (BSD_quotientAlgebra_Q 𝔭T hJ1) (Ideal.Quotient.mk 𝔓.1 x)
      * @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓.1) _ _
        (BSD_quotientAlgebra_Q 𝔭T hJ1)
        (Ideal.Quotient.mk 𝔓.1 x)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hmk, map_one]
    rw [h, zero_mul] at h1
    exact zero_ne_one h1

/-- **Component J, fibre-unit case**: at a unit `w` whose
    valuations at every prime above the transported prime
    vanish, the pinned leg of the transfer class is the
    ramification-weighted sum of the legs of `w`.  Composes
    the landed transport theorem with (a) and the per-element
    core. -/
theorem BSD_legPin_transferNormOf_fibreUnit_Q
    (𝔯 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔯) π = 1)
    [Fintype ((BSD_primeOver_Q 𝔯).primesOver
      (BSD_OLOf_Q (M.restrictScalars ℚ)))]
    (w : (↥M)ˣ)
    (hw : ∀ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)),
      BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓.1
        (BSD_unitRestrictScalars_Q w) = 0)
    (π_ : ∀ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)), (↥M)ˣ)
    (hπval : ∀ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)),
      BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓.1
        (BSD_unitRestrictScalars_Q (π_ 𝔓)) = 1) :
    BSD_legPin_Q 𝔯 π hπ
        (BSD_SchaeferClassOf_Q (BSD_transferNormOf_Q M w))
      = ∑ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
          (BSD_OLOf_Q (M.restrictScalars ℚ)),
        (𝔓.1.ramificationIdx (BSD_OLOf_Q BSD_Lfield_Q) : ZMod 2)
          * BSD_legOf_Q 𝔓.1 𝔓.2.1
              (Ideal.ne_bot_of_mem_primesOver
                (BSD_primeOver_ne_bot_Q 𝔯) 𝔓.2)
              (π_ 𝔓) (hπval 𝔓) w := by
  classical
  have h𝔭Tprime : (BSD_primeOver_Q 𝔯).IsPrime :=
    BSD_primeOver_isPrime_Q 𝔯
  have h𝔭T0 : BSD_primeOver_Q 𝔯 ≠ ⊥ := BSD_primeOver_ne_bot_Q 𝔯
  haveI : (BSD_primeOver_Q 𝔯).IsMaximal :=
    IsDedekindDomain.HeightOneSpectrum.isMaximal
      ⟨_, h𝔭Tprime, h𝔭T0⟩
  haveI : (BSD_primeOver_Q 𝔯).IsPrime := h𝔭Tprime
  set T : Finset (Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) :=
    IsDedekindDomain.primesOverFinset (BSD_primeOver_Q 𝔯)
      (BSD_OLOf_Q (M.restrictScalars ℚ)) with hTdef
  have hT : ∀ 𝔓 ∈ T, 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ := by
    intro 𝔓 h𝔓
    have hm := (IsDedekindDomain.mem_primesOverFinset_iff h𝔭T0
      (BSD_OLOf_Q (M.restrictScalars ℚ))).mp h𝔓
    exact ⟨hm.1, Ideal.ne_bot_of_mem_primesOver h𝔭T0 hm⟩
  have hu : ∀ 𝔓 ∈ T, BSD_valuationFracOf_Q (M.restrictScalars ℚ)
      𝔓 (BSD_unitRestrictScalars_Q w) = 0 := by
    intro 𝔓 h𝔓
    exact hw ⟨𝔓, (IsDedekindDomain.mem_primesOverFinset_iff h𝔭T0
      (BSD_OLOf_Q (M.restrictScalars ℚ))).mp h𝔓⟩
  obtain ⟨z₀, b₀, hz₀, hb₀, hAvoid, hrep⟩ :=
    BSD_exists_unitRepOf_Q T hT (BSD_unitRestrictScalars_Q w) hu
  have hz₀T : ∀ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
      (BSD_OLOf_Q (M.restrictScalars ℚ)), z₀ ∉ 𝔓.1 := by
    intro 𝔓
    exact (hAvoid 𝔓.1 ((IsDedekindDomain.mem_primesOverFinset_iff
      h𝔭T0 (BSD_OLOf_Q (M.restrictScalars ℚ))).mpr
      ⟨𝔓.2.1, 𝔓.2.2⟩)).1
  have hb₀T : ∀ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
      (BSD_OLOf_Q (M.restrictScalars ℚ)), b₀ ∉ 𝔓.1 := by
    intro 𝔓
    exact (hAvoid 𝔓.1 ((IsDedekindDomain.mem_primesOverFinset_iff
      h𝔭T0 (BSD_OLOf_Q (M.restrictScalars ℚ))).mpr
      ⟨𝔓.2.1, 𝔓.2.2⟩)).2
  have hmain : BSD_legPin_Q 𝔯 π hπ
        (BSD_SchaeferClassOf_Q (BSD_transferNormOf_Q M w))
      = BSD_chi_Q (Ideal.Quotient.mk (BSD_primeOver_Q 𝔯)
          (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀))
        + BSD_chi_Q (Ideal.Quotient.mk (BSD_primeOver_Q 𝔯)
          (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀)) := by
    rw [BSD_legPin_transferNormOf_Q 𝔯 π hπ M w hz₀ hb₀ hz₀T hb₀T
      hrep]
    show BSD_chi_Q (BSD_unitPartBase_Q (BSD_primeOver_Q 𝔯)
        h𝔭Tprime h𝔭T0
        (Units.map BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom π)
        ((BSD_valuationFracOf_primeOver_map_Q 𝔯 π).trans hπ)
        (Units.mk0 (BSD_normOf_Q M (w : ↥M))
          (BSD_normOf_ne_zero_Q M (w : ↥M) (Units.ne_zero w)))) = _
    rw [BSD_unitPartBase_normOf_Q (BSD_primeOver_Q 𝔯) h𝔭Tprime
      h𝔭T0
      (Units.map BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom π)
      ((BSD_valuationFracOf_primeOver_map_Q 𝔯 π).trans hπ) w hw
      hz₀ hb₀ hz₀T hb₀T hrep]
    have hne1 : Ideal.Quotient.mk (BSD_primeOver_Q 𝔯)
        (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀) ≠ 0 := by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact BSD_intNorm_not_mem_of_forall_not_mem_Q
        (BSD_primeOver_Q 𝔯) h𝔭Tprime h𝔭T0 hz₀ hz₀T
    have hne2 : Ideal.Quotient.mk (BSD_primeOver_Q 𝔯)
        (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀) ≠ 0 := by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact BSD_intNorm_not_mem_of_forall_not_mem_Q
        (BSD_primeOver_Q 𝔯) h𝔭Tprime h𝔭T0 hb₀ hb₀T
    haveI : Finite (BSD_OLOf_Q BSD_Lfield_Q ⧸ BSD_primeOver_Q 𝔯) :=
      Ring.HasFiniteQuotients.finiteQuotient h𝔭T0
    haveI : Fintype (BSD_OLOf_Q BSD_Lfield_Q ⧸ BSD_primeOver_Q 𝔯) :=
      Fintype.ofFinite _
    exact BSD_chi_div_Q hne1 hne2
  rw [hmain,
    BSD_chi_intNorm_eq_sum_Q (BSD_primeOver_Q 𝔯) h𝔭Tprime h𝔭T0
      z₀ hz₀T,
    BSD_chi_intNorm_eq_sum_Q (BSD_primeOver_Q 𝔯) h𝔭Tprime h𝔭T0
      b₀ hb₀T,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro 𝔓 _
  have h𝔓0 : 𝔓.1 ≠ ⊥ :=
    Ideal.ne_bot_of_mem_primesOver h𝔭T0 𝔓.2
  haveI : 𝔓.1.IsMaximal :=
    IsDedekindDomain.HeightOneSpectrum.isMaximal ⟨𝔓.1, 𝔓.2.1, h𝔓0⟩
  haveI : Finite (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓.1) :=
    Ring.HasFiniteQuotients.finiteQuotient h𝔓0
  haveI : Fintype (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓.1) :=
    Fintype.ofFinite _
  have hadj : BSD_unitAdjustOf_Q 𝔓.1
        (BSD_unitRestrictScalars_Q (π_ 𝔓))
        (BSD_unitRestrictScalars_Q w)
      = BSD_unitRestrictScalars_Q w := by
    rw [BSD_unitAdjustOf_Q, hw 𝔓, neg_zero, zpow_zero, mul_one]
  have hrepAdj : ((BSD_unitAdjustOf_Q 𝔓.1
          (BSD_unitRestrictScalars_Q (π_ 𝔓))
          (BSD_unitRestrictScalars_Q w)
        : ↥(M.restrictScalars ℚ)))
      = (z₀ : ↥(M.restrictScalars ℚ))
        / (b₀ : ↥(M.restrictScalars ℚ)) := by
    rw [hadj]; exact hrep
  have hup : BSD_unitPartOf_Q 𝔓.1 𝔓.2.1 h𝔓0 (π_ 𝔓) (hπval 𝔓) w
      = Ideal.Quotient.mk 𝔓.1 z₀
        / Ideal.Quotient.mk 𝔓.1 b₀ := by
    have hEq := BSD_unitPartOf_eq_of_rep_Q 𝔓.1 𝔓.2.1 h𝔓0 (π_ 𝔓)
      (hπval 𝔓) w hz₀ hb₀ (hz₀T 𝔓) (hb₀T 𝔓) hrepAdj
    have hb0mk : Ideal.Quotient.mk 𝔓.1 b₀ ≠ 0 := by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact hb₀T 𝔓
    exact (eq_div_iff hb0mk).mpr hEq
  have hz0mk : Ideal.Quotient.mk 𝔓.1 z₀ ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hz₀T 𝔓
  have hb0mk : Ideal.Quotient.mk 𝔓.1 b₀ ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hb₀T 𝔓
  have hlegw : BSD_legOf_Q 𝔓.1 𝔓.2.1
        (Ideal.ne_bot_of_mem_primesOver
          (BSD_primeOver_ne_bot_Q 𝔯) 𝔓.2) (π_ 𝔓) (hπval 𝔓) w
      = BSD_chi_Q (Ideal.Quotient.mk 𝔓.1 z₀)
        + BSD_chi_Q (Ideal.Quotient.mk 𝔓.1 b₀) := by
    show BSD_chi_Q (BSD_unitPartOf_Q 𝔓.1 𝔓.2.1 h𝔓0 (π_ 𝔓)
      (hπval 𝔓) w) = _
    rw [hup]
    exact BSD_chi_div_Q hz0mk hb0mk
  rw [hlegw, mul_add]

end G3AssemblyM

/-- The adjoin field of one element of `ℚ̄` over `L` is finite
    over `ℚ` after restricting scalars: the tower law through
    `L`. -/
theorem BSD_finiteDimensional_restrictScalars_adjoin_Q
    (z : BSD_KbarQ) :
    FiniteDimensional ℚ
      ↥((IntermediateField.adjoin ↥BSD_Lfield_Q {z}).restrictScalars
        ℚ) :=
  FiniteDimensional.trans ℚ ↥BSD_Lfield_Q
    ↥(IntermediateField.adjoin ↥BSD_Lfield_Q {z})

/-- **The G3 brick, general norm form** (`BSD_legPin_normOf_Q`):
    the pinned leg of the class of the transfer of `z` is the
    sum, over the primes above the transported prime, of the
    ramification-weighted leg of `z` plus the valuation-weighted
    pinned leg of the transfer of the isolated uniformizer.
    Both terms are load-bearing.  Proved by reduction to the
    fibre-unit case J: correcting `z` by the product of the
    isolated uniformizers raised to its valuations does not
    change any leg (the own-prime unit part of a uniformizer
    against itself is `1`, and isolation kills the sibling
    contributions), and the pinned leg of the correcting
    product is the ω-sum. -/
theorem BSD_legPin_normOf_Q
    (𝔯 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔯) π = 1)
    (M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ)
    [FiniteDimensional ↥BSD_Lfield_Q ↥M]
    [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)]
    [Fintype ((BSD_primeOver_Q 𝔯).primesOver
      (BSD_OLOf_Q (M.restrictScalars ℚ)))]
    (z : (↥M)ˣ)
    (π_ : ∀ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)), (↥M)ˣ)
    (hπval : ∀ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)),
      BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓.1
        (BSD_unitRestrictScalars_Q (π_ 𝔓)) = 1)
    (hiso : ∀ 𝔓 𝔓' : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)), 𝔓'.1 ≠ 𝔓.1 →
      BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓'.1
          (BSD_unitRestrictScalars_Q (π_ 𝔓)) = 0
        ∧ BSD_unitPartOf_Q 𝔓'.1 𝔓'.2.1
            (Ideal.ne_bot_of_mem_primesOver
              (BSD_primeOver_ne_bot_Q 𝔯) 𝔓'.2)
            (π_ 𝔓') (hπval 𝔓') (π_ 𝔓) = 1) :
    BSD_legPin_Q 𝔯 π hπ
        (BSD_SchaeferClassOf_Q (BSD_transferNormOf_Q M z))
      = ∑ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
          (BSD_OLOf_Q (M.restrictScalars ℚ)),
        ((𝔓.1.ramificationIdx (BSD_OLOf_Q BSD_Lfield_Q) : ZMod 2)
          * BSD_legOf_Q 𝔓.1 𝔓.2.1
              (Ideal.ne_bot_of_mem_primesOver
                (BSD_primeOver_ne_bot_Q 𝔯) 𝔓.2)
              (π_ 𝔓) (hπval 𝔓) z
        + (BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓.1
              (BSD_unitRestrictScalars_Q z) : ZMod 2)
          * BSD_legPin_Q 𝔯 π hπ (BSD_SchaeferClassOf_Q
              (BSD_transferNormOf_Q M (π_ 𝔓)))) := by
  classical
  have h𝔭Tprime : (BSD_primeOver_Q 𝔯).IsPrime :=
    BSD_primeOver_isPrime_Q 𝔯
  have h𝔭T0 : BSD_primeOver_Q 𝔯 ≠ ⊥ := BSD_primeOver_ne_bot_Q 𝔯
  haveI : (BSD_primeOver_Q 𝔯).IsMaximal :=
    IsDedekindDomain.HeightOneSpectrum.isMaximal
      ⟨_, h𝔭Tprime, h𝔭T0⟩
  set v : ∀ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
      (BSD_OLOf_Q (M.restrictScalars ℚ)), ℤ :=
    fun 𝔓 => BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓.1
      (BSD_unitRestrictScalars_Q z) with hvdef
  set c : (↥M)ˣ := ∏ 𝔓, (π_ 𝔓) ^ (v 𝔓) with hcdef
  set w : (↥M)ˣ := z * c⁻¹ with hwdef
  have hzc' : w * c = z := by
    rw [hwdef]
    group
  have hzc : z = w * c := hzc'.symm
  have hlegpi : ∀ 𝔓' : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)),
      BSD_legOf_Q 𝔓'.1 𝔓'.2.1
          (Ideal.ne_bot_of_mem_primesOver
            (BSD_primeOver_ne_bot_Q 𝔯) 𝔓'.2)
          (π_ 𝔓') (hπval 𝔓') (π_ 𝔓') = 0 := by
    intro 𝔓'
    have h𝔓'0 : 𝔓'.1 ≠ ⊥ :=
      Ideal.ne_bot_of_mem_primesOver (BSD_primeOver_ne_bot_Q 𝔯)
        𝔓'.2
    haveI : 𝔓'.1.IsMaximal :=
      IsDedekindDomain.HeightOneSpectrum.isMaximal
        ⟨𝔓'.1, 𝔓'.2.1, h𝔓'0⟩
    show BSD_chi_Q (BSD_unitPartOf_Q 𝔓'.1 𝔓'.2.1
      (Ideal.ne_bot_of_mem_primesOver (BSD_primeOver_ne_bot_Q 𝔯)
        𝔓'.2) (π_ 𝔓') (hπval 𝔓') (π_ 𝔓')) = 0
    rw [BSD_unitPartOf_pi_Q]
    simp [BSD_chi_Q]
  have hlegiso : ∀ 𝔓 𝔓' : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)), 𝔓'.1 ≠ 𝔓.1 →
      BSD_legOf_Q 𝔓'.1 𝔓'.2.1
          (Ideal.ne_bot_of_mem_primesOver
            (BSD_primeOver_ne_bot_Q 𝔯) 𝔓'.2)
          (π_ 𝔓') (hπval 𝔓') (π_ 𝔓) = 0 := by
    intro 𝔓 𝔓' hne
    have h𝔓'0 : 𝔓'.1 ≠ ⊥ :=
      Ideal.ne_bot_of_mem_primesOver (BSD_primeOver_ne_bot_Q 𝔯)
        𝔓'.2
    haveI : 𝔓'.1.IsMaximal :=
      IsDedekindDomain.HeightOneSpectrum.isMaximal
        ⟨𝔓'.1, 𝔓'.2.1, h𝔓'0⟩
    show BSD_chi_Q (BSD_unitPartOf_Q 𝔓'.1 𝔓'.2.1
      (Ideal.ne_bot_of_mem_primesOver (BSD_primeOver_ne_bot_Q 𝔯)
        𝔓'.2) (π_ 𝔓') (hπval 𝔓') (π_ 𝔓)) = 0
    rw [(hiso 𝔓 𝔓' hne).2]
    simp [BSD_chi_Q]
  have hlegc : ∀ 𝔓' : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)),
      BSD_legOf_Q 𝔓'.1 𝔓'.2.1
          (Ideal.ne_bot_of_mem_primesOver
            (BSD_primeOver_ne_bot_Q 𝔯) 𝔓'.2)
          (π_ 𝔓') (hπval 𝔓') c = 0 := by
    intro 𝔓'
    have h𝔓'0 : 𝔓'.1 ≠ ⊥ :=
      Ideal.ne_bot_of_mem_primesOver (BSD_primeOver_ne_bot_Q 𝔯)
        𝔓'.2
    rw [hcdef, BSD_legOf_prod_Q]
    apply Finset.sum_eq_zero
    intro 𝔓 _
    rw [BSD_legOf_zpow_Q]
    by_cases h𝔓 : 𝔓 = 𝔓'
    · subst h𝔓
      rw [hlegpi 𝔓, mul_zero]
    · rw [hlegiso 𝔓 𝔓' (fun h => h𝔓 (Subtype.ext h.symm)),
        mul_zero]
  have hwval : ∀ 𝔓' : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)),
      BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓'.1
        (BSD_unitRestrictScalars_Q w) = 0 := by
    intro 𝔓'
    have hcu : BSD_unitRestrictScalars_Q c
        = ∏ 𝔓, (BSD_unitRestrictScalars_Q (π_ 𝔓)) ^ (v 𝔓) := by
      rw [hcdef]
      rfl
    have hvalc : BSD_valuationFracOf_Q (M.restrictScalars ℚ)
        𝔓'.1 (BSD_unitRestrictScalars_Q c) = v 𝔓' := by
      rw [hcu, BSD_valuationFracOf_prod_units_Q]
      rw [Finset.sum_eq_single 𝔓']
      · rw [BSD_valuationFracOf_zpow_Q, hπval 𝔓', mul_one]
      · intro 𝔓 _ h𝔓
        rw [BSD_valuationFracOf_zpow_Q,
          (hiso 𝔓 𝔓' (fun h => h𝔓 (Subtype.ext h.symm))).1,
          mul_zero]
      · intro h
        exact absurd (Finset.mem_univ 𝔓') h
    have hwu : BSD_unitRestrictScalars_Q w
        = BSD_unitRestrictScalars_Q z
          * (BSD_unitRestrictScalars_Q c)⁻¹ := by
      rw [hwdef]
      rfl
    have hvz : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓'.1
        (BSD_unitRestrictScalars_Q z) = v 𝔓' := rfl
    rw [hwu, BSD_valuationFracOf_mul_Q, BSD_valuationFracOf_inv_Q,
      hvalc, hvz]
    exact add_neg_cancel _
  have hleg : ∀ 𝔓' : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)),
      BSD_legOf_Q 𝔓'.1 𝔓'.2.1
          (Ideal.ne_bot_of_mem_primesOver
            (BSD_primeOver_ne_bot_Q 𝔯) 𝔓'.2)
          (π_ 𝔓') (hπval 𝔓') z
      = BSD_legOf_Q 𝔓'.1 𝔓'.2.1
          (Ideal.ne_bot_of_mem_primesOver
            (BSD_primeOver_ne_bot_Q 𝔯) 𝔓'.2)
          (π_ 𝔓') (hπval 𝔓') w := by
    intro 𝔓'
    rw [← hzc', BSD_legOf_mul_Q, hlegc 𝔓', add_zero]
  calc BSD_legPin_Q 𝔯 π hπ
        (BSD_SchaeferClassOf_Q (BSD_transferNormOf_Q M z))
      = BSD_legPin_Q 𝔯 π hπ (BSD_SchaeferClassOf_Q
          (BSD_transferNormOf_Q M w
            * BSD_transferNormOf_Q M c)) := by
        rw [hzc, BSD_transferNormOf_mul_Q]
    _ = BSD_legPin_Q 𝔯 π hπ (BSD_SchaeferClassOf_Q
          (BSD_transferNormOf_Q M w))
        + BSD_legPin_Q 𝔯 π hπ (BSD_SchaeferClassOf_Q
          (BSD_transferNormOf_Q M c)) := by
        rw [BSD_SchaeferClassOf_mul_Q, BSD_legPin_mul_Q]
    _ = (∑ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
            (BSD_OLOf_Q (M.restrictScalars ℚ)),
          (𝔓.1.ramificationIdx (BSD_OLOf_Q BSD_Lfield_Q)
            : ZMod 2)
            * BSD_legOf_Q 𝔓.1 𝔓.2.1
                (Ideal.ne_bot_of_mem_primesOver
                  (BSD_primeOver_ne_bot_Q 𝔯) 𝔓.2)
                (π_ 𝔓) (hπval 𝔓) w)
        + (∑ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
            (BSD_OLOf_Q (M.restrictScalars ℚ)),
          (v 𝔓 : ZMod 2)
            * BSD_legPin_Q 𝔯 π hπ (BSD_SchaeferClassOf_Q
                (BSD_transferNormOf_Q M (π_ 𝔓)))) := by
        congr 1
        · exact BSD_legPin_transferNormOf_fibreUnit_Q 𝔯 π hπ w
            hwval π_ hπval
        · rw [hcdef, BSD_transferNormOf_prod_Q,
            BSD_SchaeferClassOf_prod_Q, BSD_legPin_prod_Q]
          apply Finset.sum_congr rfl
          intro 𝔓 _
          rw [BSD_transferNormOf_zpow_Q,
            BSD_SchaeferClassOf_zpow_Q, BSD_legPin_zpow_Q]
    _ = ∑ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
          (BSD_OLOf_Q (M.restrictScalars ℚ)),
        ((𝔓.1.ramificationIdx (BSD_OLOf_Q BSD_Lfield_Q) : ZMod 2)
          * BSD_legOf_Q 𝔓.1 𝔓.2.1
              (Ideal.ne_bot_of_mem_primesOver
                (BSD_primeOver_ne_bot_Q 𝔯) 𝔓.2)
              (π_ 𝔓) (hπval 𝔓) z
        + (v 𝔓 : ZMod 2)
          * BSD_legPin_Q 𝔯 π hπ (BSD_SchaeferClassOf_Q
              (BSD_transferNormOf_Q M (π_ 𝔓)))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro 𝔓 _
        rw [← hleg 𝔓]

/-- **The G3 brick, consumer instance** (`BSD_legPin_transferComp_Q`):
    the general norm form at the compositum transfer, with
    `M = L⟮z⟯` the adjoin field of the representative and `zM`
    its canonical unit.  The transfer agrees with the transfer
    of the adjoin unit on the nose (`BSD_transferComp_val`,
    `BSD_normDown_eq_normOf_adjoin_Q`,
    `BSD_transferNormOf_val_Q` are all `rfl`-level), so this is
    the general form applied at `zM`. -/
theorem BSD_legPin_transferComp_Q
    (𝔮 : BSD_PlaceQ) (u : (↥(BSD_compositum_Q 𝔮))ˣ)
    (𝔯 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔯) π = 1)
    [FiniteDimensional ℚ
      ↥((IntermediateField.adjoin ↥BSD_Lfield_Q
        {((u : ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)}).restrictScalars
        ℚ)]
    [Fintype ((BSD_primeOver_Q 𝔯).primesOver
      (BSD_OLOf_Q
        ((IntermediateField.adjoin ↥BSD_Lfield_Q
          {((u : ↥(BSD_compositum_Q 𝔮))
            : BSD_KbarQ)}).restrictScalars ℚ)))]
    (π_ : ∀ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q
          ((IntermediateField.adjoin ↥BSD_Lfield_Q
            {((u : ↥(BSD_compositum_Q 𝔮))
              : BSD_KbarQ)}).restrictScalars ℚ)),
      (↥(IntermediateField.adjoin ↥BSD_Lfield_Q
        {((u : ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)}))ˣ)
    (hπval : ∀ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q
          ((IntermediateField.adjoin ↥BSD_Lfield_Q
            {((u : ↥(BSD_compositum_Q 𝔮))
              : BSD_KbarQ)}).restrictScalars ℚ)),
      BSD_valuationFracOf_Q
        ((IntermediateField.adjoin ↥BSD_Lfield_Q
          {((u : ↥(BSD_compositum_Q 𝔮))
            : BSD_KbarQ)}).restrictScalars ℚ) 𝔓.1
        (BSD_unitRestrictScalars_Q (π_ 𝔓)) = 1)
    (hiso : ∀ 𝔓 𝔓' : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q
          ((IntermediateField.adjoin ↥BSD_Lfield_Q
            {((u : ↥(BSD_compositum_Q 𝔮))
              : BSD_KbarQ)}).restrictScalars ℚ)), 𝔓'.1 ≠ 𝔓.1 →
      BSD_valuationFracOf_Q
          ((IntermediateField.adjoin ↥BSD_Lfield_Q
            {((u : ↥(BSD_compositum_Q 𝔮))
              : BSD_KbarQ)}).restrictScalars ℚ) 𝔓'.1
          (BSD_unitRestrictScalars_Q (π_ 𝔓)) = 0
        ∧ BSD_unitPartOf_Q 𝔓'.1 𝔓'.2.1
            (Ideal.ne_bot_of_mem_primesOver
              (BSD_primeOver_ne_bot_Q 𝔯) 𝔓'.2)
            (π_ 𝔓') (hπval 𝔓') (π_ 𝔓) = 1) :
    BSD_legPin_Q 𝔯 π hπ
        (BSD_SchaeferClassOf_Q (BSD_transferComp_Q 𝔮 u))
      = ∑ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
          (BSD_OLOf_Q
            ((IntermediateField.adjoin ↥BSD_Lfield_Q
              {((u : ↥(BSD_compositum_Q 𝔮))
                : BSD_KbarQ)}).restrictScalars ℚ)),
        ((𝔓.1.ramificationIdx (BSD_OLOf_Q BSD_Lfield_Q) : ZMod 2)
          * BSD_legOf_Q 𝔓.1 𝔓.2.1
              (Ideal.ne_bot_of_mem_primesOver
                (BSD_primeOver_ne_bot_Q 𝔯) 𝔓.2)
              (π_ 𝔓) (hπval 𝔓)
              (Units.mk0
                ⟨((u : ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ),
                  IntermediateField.mem_adjoin_simple_self
                    ↥BSD_Lfield_Q _⟩
                (fun h => BSD_compUnit_val_ne_zero 𝔮 u
                  (congrArg Subtype.val h)))
        + (BSD_valuationFracOf_Q
              ((IntermediateField.adjoin ↥BSD_Lfield_Q
                {((u : ↥(BSD_compositum_Q 𝔮))
                  : BSD_KbarQ)}).restrictScalars ℚ) 𝔓.1
              (BSD_unitRestrictScalars_Q
                (Units.mk0
                  ⟨((u : ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ),
                    IntermediateField.mem_adjoin_simple_self
                      ↥BSD_Lfield_Q _⟩
                  (fun h => BSD_compUnit_val_ne_zero 𝔮 u
                    (congrArg Subtype.val h)))) : ZMod 2)
          * BSD_legPin_Q 𝔯 π hπ (BSD_SchaeferClassOf_Q
              (BSD_transferNormOf_Q
                (IntermediateField.adjoin ↥BSD_Lfield_Q
                  {((u : ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)})
                (π_ 𝔓)))) := by
  classical
  have hunit : BSD_transferComp_Q 𝔮 u
      = BSD_transferNormOf_Q
        (IntermediateField.adjoin ↥BSD_Lfield_Q
          {((u : ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)})
        (Units.mk0
          ⟨((u : ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ),
            IntermediateField.mem_adjoin_simple_self
              ↥BSD_Lfield_Q _⟩
          (fun h => BSD_compUnit_val_ne_zero 𝔮 u
            (congrArg Subtype.val h))) := by
    apply Units.ext
    rw [BSD_transferComp_val, BSD_transferNormOf_val_Q]
    refine congrArg _ ?_
    exact BSD_normDown_eq_normOf_adjoin_Q _
  rw [hunit]
  exact BSD_legPin_normOf_Q 𝔯 π hπ _ _ π_ hπval hiso

end Towers.BSD
