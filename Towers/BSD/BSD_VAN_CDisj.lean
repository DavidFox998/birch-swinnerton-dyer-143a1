import Towers.BSD.BSD_VAN_TwoPrimeTheory
import Towers.BSD.BSD_ChebAssembly
import Towers.BSD.BSD_E2Detection
import TauCeti.NumberTheory.Chebotarev.SplitsCompletely

/-!
# VAN — C-DISJ BUILD (Item 2, David Fox T-MEP 2027-01-01 19:29 PST)

The §27 realization of the Klein ⟨a⟩ obstruction was stated
modulo the named input **C-DISJ**: a finite Galois stage `L`
together with an element `σ ∈ BSD_D2` whose restriction to
`L` is the nontrivial stage element the stage obstruction
(`BSD_twoPrimeJoint_stage_obstruction`) consumes — in the
report's packaging, a V4 stage linearly disjoint from
`BSD_E2CoordField`, so that `(b, 1)` is realized on the
compositum.  This module formalizes C-DISJ **in exactly the
consumed form** — the realization existential itself:

  `BSD_CDISJ`: there exist a finite Galois intermediate
  field `L` and `σ ∈ BSD_D2` with `BSD_restrictHom L σ ≠ 1`.

It PROVES `BSD_CDISJ` (σ-first: a nontrivial element of
`BSD_D2` is produced from an element of `BSD_Kbar43`
outside `BSD_E2CoordField` — such an element exists because
`BSD_E2CoordField` is finite-dimensional while a root of
`X^p − 2` for a large prime `p` has degree `p` — and `L` is
the normal closure of `E2CF ⊔ K43(z)`, on which the
produced element of `Gal(L/E2CF)`, lifted to `BSD_GK`,
restricts nontrivially).  The V4/Kummer packaging of the
disjointness route is not built: the consumed existential
is proved directly, and with it the obstruction becomes
UNCONDITIONAL:

  `BSD_not_twoPrimeJoint`: `¬ BSD_TwoPrimeJoint`, hence
  `¬ BSD_KappaPlaceExists` (SOCKET-B3 as re-typed, §19).

The configuration used against the frozen statement is
`ξ = 0`, `M = F₀ = N₀ = ⊥`, the stage `L` of C-DISJ, and
two primes of `𝓞 BSD_K43` outside `BSD_S43` splitting
completely in `L` (Chebotarev at the identity class,
vendored TauCeti, read-only): at a completely split prime
every stabilizer in `Gal(L/K43)` is trivial, which is
exactly the stage hypotheses (H1)/(H2) of the landed
obstruction at this configuration.  No frozen statement
is altered; nothing is axiomatized.
-/

namespace Towers.BSD

open NumberField IntermediateField Polynomial
open scoped Pointwise

noncomputable section

-- ============================================================
-- §A. An element of `BSD_Kbar43` outside `BSD_E2CoordField`
-- ============================================================

/-- The norm on `BSD_K43` over `ℚ` is multiplicative
(determinant of the multiplication map). -/
theorem BSD_norm_mul (x y : BSD_K43) :
    Algebra.norm ℚ (x * y) = Algebra.norm ℚ x * Algebra.norm ℚ y := by
  simp only [Algebra.norm_apply]
  rw [map_mul, Module.End.mul_eq_comp, LinearMap.det_comp]

/-- The norm of a power is the power of the norm. -/
theorem BSD_norm_pow (u : BSD_K43) (n : ℕ) :
    Algebra.norm ℚ (u ^ n) = (Algebra.norm ℚ u) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Algebra.norm_apply, map_one]
    exact LinearMap.det_id
  | succ k ih =>
    rw [pow_succ u k, BSD_norm_mul, ih, pow_succ (Algebra.norm ℚ u) k]

/-- **`2` is not a `p`-th power in `BSD_K43`** for a prime
`p` exceeding `finrank ℚ BSD_K43` (which is `2`): norms give
`(N u)^p = 2^(finrank ℚ BSD_K43)` in `ℚ`, and the
`2`-adic valuation of the left side is divisible by `p`
while that of the right side is `finrank ℚ BSD_K43 < p`. -/
theorem BSD_two_not_pow {p : ℕ} (hp : p.Prime)
    (hpd : Module.finrank ℚ BSD_K43 < p) (u : BSD_K43) :
    u ^ p ≠ 2 := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnorm : (Algebra.norm ℚ u) ^ p = (2 : ℚ) ^ (Module.finrank ℚ BSD_K43) := by
    have e1 : Algebra.norm ℚ (u ^ p) = (Algebra.norm ℚ u) ^ p := BSD_norm_pow u p
    have e2 : (2 : BSD_K43) = algebraMap ℚ BSD_K43 (2 : ℚ) := by simp
    have e3 : Algebra.norm ℚ (2 : BSD_K43) = (2 : ℚ) ^ (Module.finrank ℚ BSD_K43) := by
      rw [e2, Algebra.norm_algebraMap]
    rw [h] at e1
    rw [e3] at e1
    exact e1.symm
  have hval : (p : ℤ) * padicValRat 2 (Algebra.norm ℚ u) =
      (Module.finrank ℚ BSD_K43 : ℤ) := by
    have h2 : padicValRat 2 (2 : ℚ) = 1 := by
      have h3 : (2 : ℚ) = ((2 : ℕ) : ℚ) := by norm_num
      rw [h3]
      exact padicValRat.self (by norm_num : 1 < 2)
    have h1 : padicValRat 2 ((Algebra.norm ℚ u) ^ p) =
        padicValRat 2 ((2 : ℚ) ^ (Module.finrank ℚ BSD_K43)) := by
      rw [hnorm]
    rw [padicValRat.pow, padicValRat.pow, h2, mul_one] at h1
    exact h1
  have hdpos : 0 < (Module.finrank ℚ BSD_K43 : ℤ) := by
    have : 0 < Module.finrank ℚ BSD_K43 := Module.finrank_pos
    exact_mod_cast this
  have hv := hval
  by_cases hv0 : padicValRat 2 (Algebra.norm ℚ u) ≤ 0
  · have hle : (p : ℤ) * padicValRat 2 (Algebra.norm ℚ u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hp.pos.le) hv0
    linarith
  · push_neg at hv0
    have hv1 : (1 : ℤ) ≤ padicValRat 2 (Algebra.norm ℚ u) := hv0
    have hge : (p : ℤ) * 1 ≤ (p : ℤ) * padicValRat 2 (Algebra.norm ℚ u) :=
      mul_le_mul_of_nonneg_left hv1 (by exact_mod_cast hp.pos.le)
    have hpz : (p : ℤ) ≤ (Module.finrank ℚ BSD_K43 : ℤ) := by linarith
    have hple : p ≤ Module.finrank ℚ BSD_K43 := by exact_mod_cast hpz
    linarith

/-- `BSD_E2CoordField` is finite-dimensional over `BSD_K43`
(adjoin of the finite coordinate set). -/
theorem BSD_E2CoordField_finiteDimensional :
    FiniteDimensional BSD_K43 ↥BSD_E2CoordField := by
  haveI : Finite ↥BSD_E2 := BSD_E2_finite
  haveI : Finite ↥BSD_E2CoordSet := by
    have h : BSD_E2CoordSet.Finite :=
      (Set.finite_range _).union (Set.finite_range _)
    exact Set.Finite.fintype h |>.finite
  exact IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)

/-- **An element outside `BSD_E2CoordField`.** A root `z`
of `X^p − 2` in `BSD_Kbar43`, for a prime
`p > finrank BSD_K43 ↥BSD_E2CoordField`, has minimal
polynomial of degree `p` over `BSD_K43`, so `z` cannot lie
in the finite-dimensional coordinate field. -/
theorem BSD_exists_not_mem_E2CoordField :
    ∃ z : BSD_Kbar43, z ∉ BSD_E2CoordField := by
  haveI := BSD_E2CoordField_finiteDimensional
  set n := Module.finrank BSD_K43 ↥BSD_E2CoordField with hn
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes (max (n + 1) (Module.finrank ℚ BSD_K43 + 1))
  have hpn' : n < p := lt_of_lt_of_le (Nat.lt_succ_self n) (le_trans (Nat.le_max_left _ _) hpn)
  have hpd : Module.finrank ℚ BSD_K43 < p :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (Nat.le_max_right _ _) hpn)
  have hp0 : 0 < p := hp.pos
  set f : BSD_K43[X] := X ^ p - C (2 : BSD_K43) with hf
  have hirr : Irreducible f :=
    irreducible_X_pow_sub_C_of_prime hp (fun u => BSD_two_not_pow hp hpd u)
  have hmon : f.Monic := monic_X_pow_sub_C (2 : BSD_K43) (Nat.pos_iff_ne_zero.mp hp0)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero BSD_Kbar43 f (by
    rw [hf, degree_X_pow_sub_C hp0 (2 : BSD_K43)]
    exact_mod_cast hp0.ne')
  have hmin : minpoly BSD_K43 z = f :=
    (minpoly.eq_of_irreducible_of_monic hirr hz hmon).symm
  refine ⟨z, fun hzE => ?_⟩
  have hle : (minpoly BSD_K43 (⟨z, hzE⟩ : ↥BSD_E2CoordField)).natDegree ≤ n :=
    minpoly.natDegree_le _
  have heq : minpoly BSD_K43 (⟨z, hzE⟩ : ↥BSD_E2CoordField) = minpoly BSD_K43 z := by
    have h : minpoly BSD_K43 (algebraMap ↥BSD_E2CoordField BSD_Kbar43
        (⟨z, hzE⟩ : ↥BSD_E2CoordField)) =
        minpoly BSD_K43 (⟨z, hzE⟩ : ↥BSD_E2CoordField) :=
      minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective
        ↥BSD_E2CoordField BSD_Kbar43) (⟨z, hzE⟩ : ↥BSD_E2CoordField)
    simpa only [IntermediateField.algebraMap_apply] using h.symm
  rw [heq, hmin] at hle
  have hdeg : f.natDegree = p := by
    rw [hf]
    exact natDegree_X_pow_sub_C (2 : BSD_K43)
  rw [hdeg] at hle
  exact absurd hle (not_le.mpr hpn')

-- ============================================================
-- §B. C-DISJ in the consumed form, and its proof
-- ============================================================

/-- The copy of `BSD_E2CoordField` inside a finite stage
`W`, as an intermediate field of `↥W` (comap along the
inclusion `↥W → BSD_Kbar43`). -/
noncomputable def BSD_E2CFin (W : IntermediateField BSD_K43 BSD_Kbar43) :
    IntermediateField BSD_K43 ↥W :=
  IntermediateField.comap (IsScalarTower.toAlgHom BSD_K43 ↥W BSD_Kbar43)
    BSD_E2CoordField

/-- **C-DISJ, in exactly the form the stage obstruction
consumes.** There is a finite Galois stage `L` and an
element `σ ∈ BSD_D2` whose restriction to `L` is
nontrivial.  (The §27 report packaged a sufficient route
to this realization — a V4 stage linearly disjoint from
`BSD_E2CoordField`, giving `(b, 1)` on the compositum;
the statement here is the realization itself, which is
what `BSD_twoPrimeJoint_stage_obstruction` consumes.) -/
def BSD_CDISJ : Prop :=
  ∃ (L : IntermediateField BSD_K43 BSD_Kbar43)
    (hfin : FiniteDimensional BSD_K43 L) (hgal : IsGalois BSD_K43 L)
    (σ : BSD_GK), σ ∈ BSD_D2 ∧ @BSD_restrictHom L hgal σ ≠ 1

/-- **C-DISJ is true.** σ-first construction: take
`z ∈ BSD_Kbar43` outside `BSD_E2CoordField` (§A), let
`W` be the normal closure of `BSD_E2CoordField ⊔ K43(z)`.
The extension `↥W / ↥(BSD_E2CFin W)` has degree `≥ 2`
(`z` has minimal-polynomial degree `≥ 2` over the
coordinate field), so some `φ ∈ Gal(↥W/↥(BSD_E2CFin W))`
is nontrivial; viewed in `Gal(↥W/BSD_K43)` and lifted to
`BSD_GK` along `BSD_restrictHom`, it fixes
`BSD_E2CoordField` pointwise — i.e. lies in `BSD_D2` —
and restricts to `W` as `φ ≠ 1`. -/
theorem BSD_cdisj : BSD_CDISJ := by
  obtain ⟨z, hz⟩ := BSD_exists_not_mem_E2CoordField
  haveI := BSD_E2CoordField_finiteDimensional
  -- The finite stage: normal closure of `E2CF ⊔ K43(z)`.
  set F : IntermediateField BSD_K43 BSD_Kbar43 :=
    IntermediateField.adjoin BSD_K43 (BSD_E2CoordSet ∪ {z}) with hF
  have hFfin : FiniteDimensional BSD_K43 ↥F := by
    haveI : Finite ↥BSD_E2 := BSD_E2_finite
    haveI : Finite ↥(BSD_E2CoordSet ∪ {z}) := by
      have h1 : BSD_E2CoordSet.Finite :=
        (Set.finite_range _).union (Set.finite_range _)
      have h2 : (BSD_E2CoordSet ∪ {z}).Finite :=
        h1.union (Set.finite_singleton z)
      exact Set.Finite.fintype h2 |>.finite
    exact IntermediateField.finiteDimensional_adjoin
      (fun x _ => Algebra.IsIntegral.isIntegral x)
  set W : IntermediateField BSD_K43 BSD_Kbar43 :=
    IntermediateField.normalClosure BSD_K43 ↥F BSD_Kbar43 with hW
  have hfinW : FiniteDimensional BSD_K43 ↥W := by
    haveI := hFfin
    infer_instance
  have hgalW : IsGalois BSD_K43 ↥W := inferInstance
  haveI := hfinW
  haveI := hgalW
  have hEW : BSD_E2CoordField ≤ W :=
    le_trans (IntermediateField.adjoin_le_iff.mpr
      (fun x hx => IntermediateField.subset_adjoin BSD_K43 _
        (Set.subset_union_left hx))) (IntermediateField.le_normalClosure F)
  have hzW : z ∈ W :=
    IntermediateField.le_normalClosure F
      (IntermediateField.subset_adjoin BSD_K43 _
        (Set.mem_union_right _ (Set.mem_singleton z)))
  -- `z`, viewed in `↥W`, is not in the range of `↥(BSD_E2CFin W)`.
  set E := BSD_E2CFin W with hE
  set zW : ↥W := ⟨z, hzW⟩ with hzWdef
  have hzrange : zW ∉ Set.range (algebraMap ↥E ↥W) := by
    rintro ⟨e, he⟩
    apply hz
    have hmem : ((e : ↥W) : BSD_Kbar43) ∈ BSD_E2CoordField := e.2
    have hz2 : z = ((e : ↥W) : BSD_Kbar43) := by
      have h3 := congrArg (fun w : ↥W => (w : BSD_Kbar43)) he
      rw [hzWdef] at h3
      have h4 : ((e : ↥W) : BSD_Kbar43) = z := by
        simpa only [IntermediateField.algebraMap_apply,
          IsScalarTower.algebraMap_apply] using h3
      exact h4.symm
    rw [hz2]
    exact hmem
  -- Hence `minpoly ↥E zW` has degree `≥ 2`, so `finrank ↥E ↥W ≥ 2`.
  have hdeg2 : 2 ≤ (minpoly ↥E zW).natDegree :=
    (minpoly.two_le_natDegree_iff (Algebra.IsIntegral.isIntegral zW)).mpr hzrange
  have hfin2 : 2 ≤ Module.finrank ↥E ↥W := by
    have h1 : Module.finrank ↥E ↥(IntermediateField.adjoin ↥E {zW}) =
        (minpoly ↥E zW).natDegree :=
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral zW)
    have h2 : Module.finrank ↥E ↥(IntermediateField.adjoin ↥E {zW}) ≤
        Module.finrank ↥E ↥W :=
      LinearMap.finrank_le_finrank_of_injective
        (f := (IsScalarTower.toAlgHom ↥E ↥(IntermediateField.adjoin ↥E {zW})
          ↥W).toLinearMap)
        (FaithfulSMul.algebraMap_injective _ _)
    rw [h1] at h2
    linarith
  -- A nontrivial `φ ∈ Gal(↥W/↥E)`.
  obtain ⟨φ, hφ⟩ : ∃ φ : Gal(↥W/↥E), φ ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : Subsingleton Gal(↥W/↥E) := ⟨fun a b => by rw [h a, h b]⟩
    have hcard : Nat.card Gal(↥W/↥E) = Module.finrank ↥E ↥W :=
      IsGalois.card_aut_eq_finrank ↥E ↥W
    rw [Nat.card_unique] at hcard
    linarith
  -- View `φ` in `Gal(↥W/BSD_K43)`.
  set φE : Gal(↥W/BSD_K43) := AlgEquiv.ofRingEquiv (f := φ.toRingEquiv) (fun x => by
    have h1 : algebraMap BSD_K43 ↥W x =
        algebraMap ↥E ↥W (algebraMap BSD_K43 ↥E x) :=
      (IsScalarTower.algebraMap_apply BSD_K43 ↥E ↥W x).symm
    rw [h1]
    exact AlgEquiv.commutes φ (algebraMap BSD_K43 ↥E x)) with hφE
  have hφEne : φE ≠ 1 := by
    intro h
    apply hφ
    ext w
    have h2 : φE w = (1 : Gal(↥W/BSD_K43)) w := by rw [h]
    exact congrArg (fun u : ↥W => (u : BSD_Kbar43)) h2
  -- Lift to `BSD_GK`; the lift is in `BSD_D2` and restricts to `φE`.
  obtain ⟨σ, hσ⟩ := BSD_restrictHom_surjective W φE
  have hσD2 : σ ∈ BSD_D2 := by
    rw [BSD_D2_eq_fixingSubgroup_E2CoordField,
      IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hxW : x ∈ W := hEW hx
    have e1 : σ x = ((BSD_restrictHom W σ ⟨x, hxW⟩ : ↥W) : BSD_Kbar43) :=
      (BSD_restrictHom_apply_coe W σ ⟨x, hxW⟩).symm
    rw [e1, hσ]
    have e2 : φE ⟨x, hxW⟩ = ⟨x, hxW⟩ := by
      have e3 : (⟨x, hxW⟩ : ↥W) = algebraMap ↥E ↥W ⟨⟨x, hxW⟩, by
        show ((⟨x, hxW⟩ : ↥W) : BSD_Kbar43) ∈ BSD_E2CoordField
        exact hx⟩ := by
        apply Subtype.ext
        rfl
      rw [e3]
      exact AlgEquiv.commutes φ _
    rw [e2]
  exact ⟨W, hfinW, hgalW, σ, hσD2, by rw [hσ]; exact hφEne⟩

/-! ## §C. Completely split primes and trivial stabilizers

Two primes of `𝓞 BSD_K43` outside `BSD_S43` splitting completely
in the C-DISJ stage `L` (Chebotarev at the identity class, via
the vendored TauCeti density theorem), and the consequence the
assembly consumes: at any prime of `𝓞 ↥L` above a completely
split prime, the `Gal(↥L/BSD_K43)`-stabilizer (model action) is
trivial, since its cardinality is `ramificationIdx * inertiaDeg
= 1 * 1`. -/

/-- **Completely split primes exist outside any finite set.**
The identity-class Frobenius prime set is infinite (vendored
Chebotarev), so its `asIdeal` image avoids any prescribed finite
`T`; any member splits completely in `L`, and a prime of
`𝓞 ↥L` above it is produced by the Frobenius realisation. -/
theorem BSD_exists_prime_split (L : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 L] [IsGalois BSD_K43 L]
    (T : Finset (Ideal (𝓞 BSD_K43))) :
    ∃ (x : IsDedekindDomain.HeightOneSpectrum (𝓞 BSD_K43)),
      x ∈ NumberField.Chebotarev.frobeniusPrimeSet BSD_K43 ↥L 1 ∧
      x.asIdeal ∉ T ∧
      ∃ 𝔓 : Ideal (𝓞 ↥L), 𝔓.IsPrime ∧ 𝔓.LiesOver x.asIdeal := by
  have hinf := NumberField.Chebotarev.infinite_frobeniusPrimeSet BSD_K43 ↥L
    (ConjClasses.mk (1 : Gal(↥L/BSD_K43)))
  rw [← ConjClasses.one_eq_mk_one] at hinf
  have himg : (IsDedekindDomain.HeightOneSpectrum.asIdeal ''
      NumberField.Chebotarev.frobeniusPrimeSet BSD_K43 ↥L 1).Infinite :=
    hinf.image IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn
  obtain ⟨𝔭, ⟨x, hx, rfl⟩, h𝔭T⟩ := himg.exists_notMem_finset T
  obtain ⟨Q, -⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk
      (σ := (1 : Gal(↥L/BSD_K43))) hx
  exact ⟨x, hx, h𝔭T, Q.1, Q.2.1, Q.2.2⟩

/-- **Transport, converse direction.** Stabilizer membership for
`Gal(↥N/BSD_K43)` on `𝓞 ↥N` transports from the model's action
to Mathlib's generic action (the converse of
`BSD_Cheb_stabilizer_transport`, same proof mirrored). -/
theorem BSD_stabilizer_generic_of_model
    (N : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N] [IsGalois BSD_K43 N]
    (σ : Gal(↥N/BSD_K43)) (𝔓 : Ideal (𝓞 ↥N))
    (h : σ ∈ MulAction.stabilizer Gal(↥N/BSD_K43) 𝔓) :
    σ ∈ @MulAction.stabilizer Gal(↥N/BSD_K43) (Ideal (𝓞 ↥N)) _
      (@DistribMulAction.toMulAction Gal(↥N/BSD_K43) (Ideal (𝓞 ↥N)) _ _
        (@Ideal.pointwiseDistribMulAction Gal(↥N/BSD_K43) (𝓞 ↥N) _ _
          (@NumberField.RingOfIntegers.instMulSemiringAction ↥N _
            Gal(↥N/BSD_K43) _ _))) 𝔓 := by
  have hmap : 𝔓.map (MulSemiringAction.toRingHom _ _ σ) = 𝔓 := h
  have hcoe : ∀ y : 𝓞 ↥N, ((@MulSemiringAction.toRingHom
      Gal(↥N/BSD_K43) _ (𝓞 ↥N) _
      (@NumberField.RingOfIntegers.instMulSemiringAction ↥N _
        Gal(↥N/BSD_K43) _ _) σ) y : ↥N) = σ (y : ↥N) := by
    intro y
    rw [MulSemiringAction.toRingHom_apply]
    rfl
  have hRH : (MulSemiringAction.toRingHom Gal(↥N/BSD_K43) (𝓞 ↥N) σ) =
      (@MulSemiringAction.toRingHom Gal(↥N/BSD_K43) _ (𝓞 ↥N) _
        (@NumberField.RingOfIntegers.instMulSemiringAction ↥N _
          Gal(↥N/BSD_K43) _ _) σ) := by
    refine RingHom.ext fun y => ?_
    apply Subtype.ext
    show ((MulSemiringAction.toRingHom Gal(↥N/BSD_K43) (𝓞 ↥N) σ) y :
        ↥N) = ((@MulSemiringAction.toRingHom Gal(↥N/BSD_K43) _ (𝓞 ↥N) _
        (@NumberField.RingOfIntegers.instMulSemiringAction ↥N _
          Gal(↥N/BSD_K43) _ _) σ) y : ↥N)
    rw [MulSemiringAction.toRingHom_apply, BSD_gal_smul_coe, hcoe]
  have hmap2 : 𝔓.map (@MulSemiringAction.toRingHom Gal(↥N/BSD_K43) _
      (𝓞 ↥N) _ (@NumberField.RingOfIntegers.instMulSemiringAction ↥N _
        Gal(↥N/BSD_K43) _ _) σ) = 𝔓 := by
    rw [← hRH]
    exact hmap
  exact hmap2

/-- **Trivial stabilizer at a completely split prime.** If
`𝔓` of `𝓞 ↥L` has ramification index `1` and inertia degree
`1` over `𝓞 BSD_K43`, its stabilizer in `Gal(↥L/BSD_K43)`
(model action) is `⊥`: the generic stabilizer has cardinality
`1 * 1 = 1` by `Ideal.card_stabilizer_eq`, and the model
stabilizer transports into it. -/
theorem BSD_stabilizer_eq_bot_of_split (L : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 L] [IsGalois BSD_K43 L]
    (𝔓 : Ideal (𝓞 ↥L)) (h𝔓 : 𝔓.IsPrime)
    (hram : 𝔓.ramificationIdx (𝓞 BSD_K43) = 1)
    (hiner : 𝔓.inertiaDeg (𝓞 BSD_K43) = 1) :
    MulAction.stabilizer Gal(↥L/BSD_K43) 𝔓 = ⊥ := by
  haveI := h𝔓
  haveI : IsGaloisGroup Gal(↥L/BSD_K43) (𝓞 BSD_K43) (𝓞 ↥L) :=
    IsGaloisGroup.of_isFractionRing Gal(↥L/BSD_K43) (𝓞 BSD_K43) (𝓞 ↥L)
      BSD_K43 ↥L
  have hgen : @MulAction.stabilizer Gal(↥L/BSD_K43) (Ideal (𝓞 ↥L)) _
      (@DistribMulAction.toMulAction Gal(↥L/BSD_K43) (Ideal (𝓞 ↥L)) _ _
        (@Ideal.pointwiseDistribMulAction Gal(↥L/BSD_K43) (𝓞 ↥L) _ _
          (@NumberField.RingOfIntegers.instMulSemiringAction ↥L _
            Gal(↥L/BSD_K43) _ _))) 𝔓 = ⊥ := by
    apply Subgroup.eq_bot_of_card_eq
    have hc : Nat.card ↥(@MulAction.stabilizer Gal(↥L/BSD_K43)
        (Ideal (𝓞 ↥L)) _
        (@DistribMulAction.toMulAction Gal(↥L/BSD_K43) (Ideal (𝓞 ↥L)) _ _
          (@Ideal.pointwiseDistribMulAction Gal(↥L/BSD_K43) (𝓞 ↥L) _ _
            (@NumberField.RingOfIntegers.instMulSemiringAction ↥L _
              Gal(↥L/BSD_K43) _ _))) 𝔓) =
        (𝔓.under (𝓞 BSD_K43)).ramificationIdxIn (𝓞 ↥L) *
          (𝔓.under (𝓞 BSD_K43)).inertiaDegIn (𝓞 ↥L) := by
      letI : MulSemiringAction Gal(↥L/BSD_K43) (𝓞 ↥L) :=
        @NumberField.RingOfIntegers.instMulSemiringAction ↥L _
          Gal(↥L/BSD_K43) _ _
      exact Ideal.card_stabilizer_eq (𝔓.under (𝓞 BSD_K43)) 𝔓
    rw [hc, Ideal.ramificationIdxIn_eq_ramificationIdx
        (𝔓.under (𝓞 BSD_K43)) 𝔓 Gal(↥L/BSD_K43),
      Ideal.inertiaDegIn_eq_inertiaDeg
        (𝔓.under (𝓞 BSD_K43)) 𝔓 Gal(↥L/BSD_K43), hram, hiner, mul_one]
  refine le_antisymm ?_ bot_le
  intro σ hσ
  have hσg := BSD_stabilizer_generic_of_model L σ 𝔓 hσ
  rw [hgen] at hσg
  exact hσg

/-- **Closure primes over a given finite-level prime exist**
(the `BSD_HMW_Step2a_LocalFactII` pattern, isolated): every
prime of `𝓞 ↥M` is the `M`-contraction of a prime of
`BSD_IntClosureK`. -/
theorem BSD_exists_contractedPrimeM_eq
    (M : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    (𝔓 : Ideal (𝓞 ↥M)) (h𝔓 : 𝔓.IsPrime) :
    ∃ 𝔓t : Ideal BSD_IntClosureK, 𝔓t.IsPrime ∧
      BSD_contractedPrimeM M 𝔓t = 𝔓 := by
  classical
  haveI := h𝔓
  have hInt : Algebra.IsIntegral (𝓞 ↥M) BSD_IntClosureK :=
    ⟨fun x => IsIntegral.tower_top (integralClosure.isIntegral x)⟩
  have hinj : Function.Injective (BSD_intClosureEmbed M) := by
    intro a b hab
    have h2 := congrArg (fun z : BSD_IntClosureK => (z : BSD_Kbar43)) hab
    rw [BSD_intClosureEmbed_coe, BSD_intClosureEmbed_coe] at h2
    exact Subtype.ext (FaithfulSMul.algebraMap_injective ↥M BSD_Kbar43 h2)
  obtain ⟨𝔓t, h𝔓tprime, h𝔓tunder⟩ := by
    haveI := hInt
    exact Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain 𝔓 (by
      rw [BSD_algebraMap_intClosureEmbed,
        (RingHom.injective_iff_ker_eq_bot _).mp hinj]
      exact bot_le)
  exact ⟨𝔓t, h𝔓tprime, h𝔓tunder⟩

/-- **Contraction to the base factors through any intermediate
contraction:** the `𝓞 BSD_K43`-prime under an `M`-contraction
is the direct contraction `BSD_contractedPrimeK43`. -/
theorem BSD_contractedPrimeM_under_eq_contractedPrimeK43
    (M : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    (𝔓t : Ideal BSD_IntClosureK) :
    (BSD_contractedPrimeM M 𝔓t).under (𝓞 BSD_K43) =
      BSD_contractedPrimeK43 𝔓t := by
  have hOK : BSD_OK43ToIntClosure = (BSD_intClosureEmbed M).comp
      (algebraMap (𝓞 BSD_K43) (𝓞 ↥M)) := by
    apply RingHom.ext
    intro y
    apply Subtype.ext
    show algebraMap BSD_K43 BSD_Kbar43 (y : BSD_K43) =
      ((BSD_intClosureEmbed M (algebraMap (𝓞 BSD_K43) (𝓞 ↥M) y) :
        BSD_IntClosureK) : BSD_Kbar43)
    rw [BSD_intClosureEmbed_coe]
    show algebraMap BSD_K43 BSD_Kbar43 (y : BSD_K43) =
      algebraMap ↥M BSD_Kbar43 (algebraMap BSD_K43 ↥M (y : BSD_K43))
    exact (IsScalarTower.algebraMap_apply BSD_K43 ↥M BSD_Kbar43
      (y : BSD_K43)).symm
  have e2 : BSD_contractedPrimeM M 𝔓t =
      𝔓t.comap (BSD_intClosureEmbed M) := rfl
  calc (BSD_contractedPrimeM M 𝔓t).under (𝓞 BSD_K43)
      = (BSD_contractedPrimeM M 𝔓t).comap
          (algebraMap (𝓞 BSD_K43) (𝓞 ↥M)) := rfl
    _ = (𝔓t.comap (BSD_intClosureEmbed M)).comap
          (algebraMap (𝓞 BSD_K43) (𝓞 ↥M)) := by rw [e2]
    _ = 𝔓t.comap ((BSD_intClosureEmbed M).comp
          (algebraMap (𝓞 BSD_K43) (𝓞 ↥M))) := by rw [Ideal.comap_comap]
    _ = 𝔓t.comap BSD_OK43ToIntClosure := by rw [hOK]
    _ = BSD_contractedPrimeK43 𝔓t := rfl

/-- **Restriction to `⊥` is trivial:** every element of
`↥(⊥ : IntermediateField BSD_K43 BSD_Kbar43)` is a base
scalar, fixed by any `BSD_K43`-automorphism. -/
theorem BSD_restrictHom_bot_eq_one (σ : BSD_GK) :
    BSD_restrictHom (⊥ : IntermediateField BSD_K43 BSD_Kbar43) σ = 1 := by
  ext x
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp x.2
  have hx : x = algebraMap BSD_K43
      ↥(⊥ : IntermediateField BSD_K43 BSD_Kbar43) a := by
    apply Subtype.ext
    show (x : BSD_Kbar43) = algebraMap BSD_K43 BSD_Kbar43 a
    exact ha.symm
  rw [hx, BSD_restrictHom_apply_coe]
  exact AlgEquiv.commutes σ a

/-! ## §D. The unconditional obstruction

Assembly: C-DISJ's stage `L` and element `σ`, the frozen
configuration `ξ = 0`, `M = F₀ = N₀ = ⊥`, and two completely
split primes outside `BSD_S43`.  At `N₀ = ⊥` every hypothesis
of `BSD_TwoPrimeJoint` is satisfiable — `Gal(↥⊥/BSD_K43)` is
trivial, so `σ` stabilizes every `𝔓N` — while the stage
obstruction's H1/H2 hold at `L`: H1 because the decomposition
group at the first split prime restricts into the (trivial)
stabilizer of its `L`-contraction, H2 because every prime of
the produced fiber lies over the second split prime, whose
`L`-stabilizers are likewise trivial, against
`BSD_restrictHom L σ ≠ 1`. -/

/-- **The unconditional obstruction, conditional form.** From
C-DISJ, `BSD_TwoPrimeJoint` (SOCKET-B3, frozen form) is
false. -/
theorem BSD_not_twoPrimeJoint_of_cdisj (hC : BSD_CDISJ) :
    ¬ BSD_TwoPrimeJoint := by
  obtain ⟨L, hfin, hgal, σ, hσD2, hσL⟩ := hC
  haveI := hfin
  haveI := hgal
  intro hJ
  obtain ⟨x₁, hx₁, h𝔭₁S, 𝔓₁, h𝔓₁pr, h𝔓₁lies⟩ :=
    BSD_exists_prime_split L BSD_S43
  obtain ⟨x₂, hx₂, h𝔭₂S, 𝔓₂, h𝔓₂pr, h𝔓₂lies⟩ :=
    BSD_exists_prime_split L (insert x₁.asIdeal BSD_S43)
  have h𝔭₂S' : x₂.asIdeal ∉ BSD_S43 :=
    fun h => h𝔭₂S (Finset.mem_insert_of_mem h)
  obtain ⟨𝔓t₁, h𝔓t₁pr, h𝔓t₁M⟩ := BSD_exists_contractedPrimeM_eq L 𝔓₁ h𝔓₁pr
  obtain ⟨𝔓t₂, h𝔓t₂pr, h𝔓t₂M⟩ := BSD_exists_contractedPrimeM_eq L 𝔓₂ h𝔓₂pr
  have hK₁ : BSD_contractedPrimeK43 𝔓t₁ = x₁.asIdeal := by
    have h2 := BSD_contractedPrimeM_under_eq_contractedPrimeK43 L 𝔓t₁
    rw [h𝔓t₁M, ← h𝔓₁lies.over] at h2
    exact h2.symm
  have hK₂ : BSD_contractedPrimeK43 𝔓t₂ = x₂.asIdeal := by
    have h2 := BSD_contractedPrimeM_under_eq_contractedPrimeK43 L 𝔓t₂
    rw [h𝔓t₂M, ← h𝔓₂lies.over] at h2
    exact h2.symm
  have h𝔓t₁ne : 𝔓t₁ ≠ ⊥ := by
    intro h
    rw [h] at hK₁
    have hbot : BSD_contractedPrimeK43 (⊥ : Ideal BSD_IntClosureK) = ⊥ := by
      show (⊥ : Ideal BSD_IntClosureK).comap BSD_OK43ToIntClosure = ⊥
      exact Ideal.comap_bot_of_injective _
        (fun a b hab => Subtype.ext
          (FaithfulSMul.algebraMap_injective BSD_K43 BSD_Kbar43
            (congrArg (fun z : BSD_IntClosureK => (z : BSD_Kbar43)) hab)))
    rw [hbot] at hK₁
    exact x₁.ne_bot hK₁.symm
  set 𝔓₀ : BSD_PlaceK := ⟨𝔓t₁, h𝔓t₁pr, h𝔓t₁ne⟩ with h𝔓₀
  have h𝔓₀S : BSD_contractedPrimeK43 𝔓₀.1 ∉ BSD_S43 := by
    show BSD_contractedPrimeK43 𝔓t₁ ∉ BSD_S43
    rw [hK₁]
    exact h𝔭₁S
  haveI := h𝔓₁pr
  haveI := h𝔓₁lies
  have hram₁ : 𝔓₁.ramificationIdx (𝓞 BSD_K43) = 1 := by
    have hun := NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet
      hx₁ 𝔓₁
    haveI := hun
    exact Ideal.ramificationIdx_eq_one 𝔓₁ (𝓞 BSD_K43)
  have hiner₁ : 𝔓₁.inertiaDeg (𝓞 BSD_K43) = 1 :=
    NumberField.Chebotarev.inertiaDeg_eq_one_of_mem_frobeniusPrimeSet_one
      hx₁ 𝔓₁
  have hstab₁ : MulAction.stabilizer Gal(↥L/BSD_K43) 𝔓₁ = ⊥ :=
    BSD_stabilizer_eq_bot_of_split L 𝔓₁ h𝔓₁pr hram₁ hiner₁
  have H1 : ∀ d : BSD_GK, d ∈ BSD_decompGroup 𝔓₀.1 →
      BSD_restrictHom (⊥ : IntermediateField BSD_K43 BSD_Kbar43) d = 1 →
      BSD_restrictHom L d = 1 := by
    intro d hd _
    have hmem : BSD_restrictHom L d ∈
        MulAction.stabilizer Gal(↥L/BSD_K43) (BSD_contractedPrimeM L 𝔓t₁) :=
      BSD_map_decompGroup_le L 𝔓t₁ (Subgroup.mem_map.mpr ⟨d, hd, rfl⟩)
    rw [h𝔓t₁M, hstab₁] at hmem
    exact Subgroup.mem_bot.mp hmem
  have H2 : ∀ 𝔓t : Ideal BSD_IntClosureK, 𝔓t.IsPrime →
      BSD_contractedPrimeM (⊥ : IntermediateField BSD_K43 BSD_Kbar43) 𝔓t =
        BSD_contractedPrimeM (⊥ : IntermediateField BSD_K43 BSD_Kbar43) 𝔓t₂ →
      BSD_restrictHom L σ ∉
        MulAction.stabilizer Gal(↥L/BSD_K43) (BSD_contractedPrimeM L 𝔓t) := by
    intro 𝔓t hpr hctr hmem
    have hK : BSD_contractedPrimeK43 𝔓t = x₂.asIdeal := by
      have e1 := BSD_contractedPrimeM_under_eq
        (⊥ : IntermediateField BSD_K43 BSD_Kbar43) L 𝔓t 𝔓t₂ hctr
      rw [BSD_contractedPrimeM_under_eq_contractedPrimeK43,
        BSD_contractedPrimeM_under_eq_contractedPrimeK43, hK₂] at e1
      exact e1
    have hprL : (BSD_contractedPrimeM L 𝔓t).IsPrime := by
      haveI := hpr
      exact inferInstanceAs (𝔓t.comap (BSD_intClosureEmbed L)).IsPrime
    have hliesL : (BSD_contractedPrimeM L 𝔓t).LiesOver x₂.asIdeal :=
      ⟨by rw [BSD_contractedPrimeM_under_eq_contractedPrimeK43, hK]⟩
    haveI := hprL
    haveI := hliesL
    have hram : (BSD_contractedPrimeM L 𝔓t).ramificationIdx
        (𝓞 BSD_K43) = 1 := by
      have hun := NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet
        hx₂ (BSD_contractedPrimeM L 𝔓t)
      haveI := hun
      exact Ideal.ramificationIdx_eq_one _ _
    have hiner : (BSD_contractedPrimeM L 𝔓t).inertiaDeg (𝓞 BSD_K43) = 1 :=
      NumberField.Chebotarev.inertiaDeg_eq_one_of_mem_frobeniusPrimeSet_one
        hx₂ _
    have hstab : MulAction.stabilizer Gal(↥L/BSD_K43)
        (BSD_contractedPrimeM L 𝔓t) = ⊥ :=
      BSD_stabilizer_eq_bot_of_split L _ hprL hram hiner
    rw [hstab] at hmem
    exact hσL (Subgroup.mem_bot.mp hmem)
  have hstabN₀ : BSD_restrictHom
      (⊥ : IntermediateField BSD_K43 BSD_Kbar43) σ ∈
      MulAction.stabilizer
        Gal(↥(⊥ : IntermediateField BSD_K43 BSD_Kbar43)/BSD_K43)
        (BSD_contractedPrimeM (⊥ : IntermediateField BSD_K43 BSD_Kbar43)
          𝔓t₂) := by
    rw [BSD_restrictHom_bot_eq_one]
    exact one_mem _
  have hMfix : σ ∈ (⊥ : IntermediateField BSD_K43 BSD_Kbar43).fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_bot]
    exact Subgroup.mem_top σ
  obtain ⟨𝔓t, hpr, hctr, d, hd0, hdN, htrans⟩ :=
    hJ 0 BSD_zero_mem_selmer2 σ hσD2
      (⊥ : IntermediateField BSD_K43 BSD_Kbar43) hMfix 𝔓₀ h𝔓₀S
      (⊥ : IntermediateField BSD_K43 BSD_Kbar43)
      (BSD_isVanishingFieldAt_zero_bot 𝔓₀)
      (⊥ : IntermediateField BSD_K43 BSD_Kbar43) le_rfl le_rfl
      (BSD_contractedPrimeM (⊥ : IntermediateField BSD_K43 BSD_Kbar43) 𝔓t₂)
      hstabN₀
  exact BSD_twoPrimeJoint_stage_obstruction
    (⊥ : IntermediateField BSD_K43 BSD_Kbar43) L σ 𝔓₀
    (BSD_contractedPrimeM (⊥ : IntermediateField BSD_K43 BSD_Kbar43) 𝔓t₂)
    H1 H2 ⟨𝔓t, hpr, hctr, d, hd0, hdN, htrans⟩

/-- **SOCKET-B3 is false, unconditionally.** `BSD_TwoPrimeJoint`
— the frozen two-prime joint prescription, equivalent to
`(κ-PLACE)∃` — does not hold: the ξ = 0, `M = F₀ = N₀ = ⊥`
configuration with the C-DISJ stage is a counterexample, with
no hypothesis. -/
theorem BSD_not_twoPrimeJoint : ¬ BSD_TwoPrimeJoint :=
  BSD_not_twoPrimeJoint_of_cdisj BSD_cdisj

/-- **`(κ-PLACE)∃` is false, unconditionally** (via the frozen
equivalence `BSD_twoPrimeJoint_iff_kappaPlaceExists`). -/
theorem BSD_not_kappaPlaceExists : ¬ BSD_KappaPlaceExists :=
  fun h => BSD_not_twoPrimeJoint (BSD_twoPrimeJoint_of_kappaPlaceExists h)

end

end Towers.BSD
