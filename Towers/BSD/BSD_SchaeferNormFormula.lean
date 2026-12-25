/- BSD_SchaeferNormFormula.lean — (b2) TRANSPORT ASSEMBLY:
   the norm formula for the Schaefer valuations. For a finite
   subextension M of ℚ̄ over L and a prime 𝔭 of 𝓞_L, the
   𝔭-valuation of the norm of a unit of M is the sum over the
   primes of 𝓞_M above 𝔭 of the inertia degree times the
   valuation at that prime:

     v_𝔭(N_{M/L} z) = ∑ 𝔓|𝔭 f(𝔓/𝔭) · v_𝔓(z)

   (BSD_valuationFracOf_normOf_Q, finset form;
   BSD_valuationFracOf_normOf_subtype_Q, the banked subtype
   form over 𝔭.primesOver). Assembly: prime transport along
   the L-model equivalence (T1), ideal factorization under
   ring maps (T2a/T2b), automorphism transport and Galois
   orbit counting in the normal closure (T3/T4/OC/FI),
   descent through the intermediate prime sum. Recovery
   landing 2026-12-24: the assembly draft of the first
   Track B agent, completed and gated by the Fire 2
   recovery agent. -/

import Towers.BSD.BSD_SchaeferNormCompat
import Towers.BSD.BSD_SchaeferValuationOf
import Towers.BSD.BSD_SchaeferSUnitGen
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.RamificationInertia.Inertia

namespace Towers.BSD

open UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- Factorization of a prime ideal (monoid prime) is the singleton. -/
theorem BSD_factorization_prime_Q {Q : Ideal R} (hQ : Prime Q) :
    factorization Q = Finsupp.single Q 1 := by
  rw [factorization, UniqueFactorizationMonoid.normalizedFactors_irreducible
    hQ.irreducible, normalize_eq]
  ext P
  simp [Finsupp.single_apply]

/-- Factorization of a finset product of ideals, evaluated at a prime. -/
theorem BSD_factorization_prod_apply_Q {ι : Type*} (f : ι → Ideal R)
    (P : Ideal R) :
    ∀ s : Finset ι, (∀ i ∈ s, f i ≠ ⊥) →
      factorization (∏ i ∈ s, f i) P
        = ∑ i ∈ s, factorization (f i) P := by
  classical
  intro s
  induction s using Finset.induction with
  | empty => intro _; simp [factorization_one, ← Ideal.one_eq_top]
  | insert a s has ih =>
    intro hf
    rw [Finset.prod_insert has, Finset.sum_insert has,
      factorization_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr
          (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      Finsupp.add_apply,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Associated ideals are equal. -/
theorem BSD_associated_ideal_eq_Q {I J : Ideal R} (h : Associated I J) :
    I = J := by
  obtain ⟨u, hu⟩ := h
  have hu1 : (u : Ideal R) = ⊤ := by
    apply eq_top_iff.mpr
    calc ⊤ = (u : Ideal R) * ((u⁻¹ : (Ideal R)ˣ) : Ideal R) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one,
            Ideal.one_eq_top]
    _ ≤ (u : Ideal R) := by
          apply Ideal.mul_le.mpr
          intro a ha b _
          exact Ideal.mul_mem_right _ _ ha
  calc I = I * ⊤ := (Ideal.mul_top I).symm
  _ = I * (u : Ideal R) := by rw [hu1]
  _ = J := hu

/-- An ideal in the support of a factorization is prime (monoid
    prime) and nonzero. -/
theorem BSD_prime_of_mem_support_factorization_Q {I Q : Ideal R}
    (hI : I ≠ ⊥) (hQ : Q ∈ (factorization I).support) :
    Prime Q ∧ Q ≠ (0 : Ideal R) := by
  rw [support_factorization] at hQ
  have hmem : Q ∈ UniqueFactorizationMonoid.normalizedFactors I :=
    Multiset.mem_toFinset.mp hQ
  have hprime : Prime Q :=
    UniqueFactorizationMonoid.prime_of_normalized_factor _ hmem
  exact ⟨hprime, hprime.ne_zero⟩

/-- Reconstruction: an ideal is the product of its prime powers. -/
theorem BSD_factorization_prod_pow_eq_self_Q {I : Ideal R} (hI : I ≠ ⊥) :
    (factorization I).prod (· ^ ·) = I := by
  classical
  apply BSD_associated_ideal_eq_Q
  have hsupp : ∀ Q ∈ (factorization I).support,
      Q ^ (factorization I Q) ≠ (0 : Ideal R) := by
    intro Q hQ
    obtain ⟨hQprime, hQ0⟩ :=
      BSD_prime_of_mem_support_factorization_Q hI hQ
    exact pow_ne_zero _ hQ0
  have hprod0 : (factorization I).prod (· ^ ·) ≠ (0 : Ideal R) := by
    rw [Finsupp.prod]
    exact Finset.prod_ne_zero_iff.mpr hsupp
  have hI0 : I ≠ (0 : Ideal R) := by rwa [← Ideal.zero_eq_bot] at hI
  apply associated_of_factorization_eq _ _ hprod0 hI0
  ext P
  show factorization (∏ Q ∈ (factorization I).support,
      Q ^ (factorization I Q)) P = factorization I P
  rw [BSD_factorization_prod_apply_Q _ P _ hsupp]
  by_cases hP : P ∈ (factorization I).support
  · rw [Finset.sum_eq_single P]
    · rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        BSD_factorization_prime_Q
          (BSD_prime_of_mem_support_factorization_Q hI hP).1,
        Finsupp.single_apply, if_pos rfl, mul_one]
    · intro Q hQ hQP
      rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        BSD_factorization_prime_Q
          (BSD_prime_of_mem_support_factorization_Q hI hQ).1,
        Finsupp.single_apply, if_neg hQP, mul_zero]
    · intro hP'
      exact absurd hP hP'
  · have h0 : factorization I P = 0 := Finsupp.notMem_support_iff.mp hP
    rw [h0]
    apply Finset.sum_eq_zero
    intro Q hQ
    rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      BSD_factorization_prime_Q
        (BSD_prime_of_mem_support_factorization_Q hI hQ).1,
      Finsupp.single_apply, if_neg (fun hQP : Q = P => hP (by simpa [hQP] using hQ)), mul_zero]


/-- Ideal.map over a finset product. -/
theorem BSD_ideal_map_prod_Q {S : Type*} [CommRing S] (f : R →+* S)
    {ι : Type*} (s : Finset ι) (g : ι → Ideal R) :
    Ideal.map f (∏ i ∈ s, g i) = ∏ i ∈ s, Ideal.map f (g i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    rw [Ideal.one_eq_top, Ideal.one_eq_top]
    apply le_antisymm le_top
    conv_lhs => rw [← Ideal.span_singleton_one]
    rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, ← RingHom.map_one f]
    exact Ideal.mem_map_of_mem f trivial
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, Ideal.map_mul, ih]

/-- The linchpin: the factorization of the image of a prime ideal at
    a prime above it is the ramification index. -/
theorem BSD_factorization_map_prime_above_Q {S : Type*} [CommRing S]
    [IsDomain S] [IsDedekindDomain S] [Algebra R S] (p : Ideal R)
    (P : Ideal S) (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hp0 : Ideal.map (algebraMap R S) p ≠ ⊥) :
    factorization (Ideal.map (algebraMap R S) p) P
      = Ideal.ramificationIdx' p P := by
  rw [factorization_eq_count,
    Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count
      hp0 hP hP0]

/-- (T2b): the factorization of an image ideal expands over the
    factorization of the source, with ramification indices. -/
theorem BSD_factorization_map_apply_Q {S : Type*} [CommRing S]
    [IsDomain S] [IsDedekindDomain S] [Algebra R S]
    (hf : Function.Injective (algebraMap R S)) {I : Ideal R} (hI : I ≠ ⊥)
    (P : Ideal S) (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    factorization (Ideal.map (algebraMap R S) I) P
      = ∑ Q ∈ (factorization I).support,
          factorization I Q * Ideal.ramificationIdx' Q P := by
  classical
  have hmapQ0 : ∀ Q ∈ (factorization I).support,
      Ideal.map (algebraMap R S) Q ≠ ⊥ := by
    intro Q hQ
    obtain ⟨hQprime, hQ0⟩ := BSD_prime_of_mem_support_factorization_Q hI hQ
    intro h
    have hle : Q ≤ Ideal.comap (algebraMap R S) ⊥ :=
      Ideal.map_le_iff_le_comap.mp h.le
    rw [Ideal.comap_bot_of_injective _ hf] at hle
    exact hQ0 (by rw [Ideal.zero_eq_bot]; exact le_bot_iff.mp hle)
  have hne : ∀ Q ∈ (factorization I).support,
      Ideal.map (algebraMap R S) (Q ^ (factorization I Q)) ≠ ⊥ := by
    intro Q hQ
    rw [Ideal.map_pow]
    exact pow_ne_zero _ (by
      have h0 := hmapQ0 Q hQ
      rwa [← Ideal.zero_eq_bot] at h0)
  conv_lhs => rw [← BSD_factorization_prod_pow_eq_self_Q hI]
  rw [Finsupp.prod, BSD_ideal_map_prod_Q,
    BSD_factorization_prod_apply_Q _ P _ hne]
  apply Finset.sum_congr rfl
  intro Q hQ
  rw [Ideal.map_pow, factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    BSD_factorization_map_prime_above_Q Q P hP hP0 (hmapQ0 Q hQ)]

/-- Ideal.map along a ring equivalence is injective on ideals. -/
theorem BSD_ideal_map_injective_Q {S : Type*} [CommRing S]
    (e : R ≃+* S) :
    Function.Injective (Ideal.map e.toRingHom) := by
  have hleft : Function.LeftInverse (Ideal.map e.symm.toRingHom)
      (Ideal.map e.toRingHom) := by
    intro I
    rw [Ideal.map_map]
    have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by
      ext x
      simp
    rw [hcomp, Ideal.map_id]
  exact hleft.injective

/-- (T2a): factorization transport along a ring equivalence — the
    factorization of the image at a prime is the factorization of the
    source at the contracted prime. -/
theorem BSD_factorization_map_equiv_Q {S : Type*} [CommRing S]
    [IsDomain S] [IsDedekindDomain S] (e : R ≃+* S) {I : Ideal R}
    (hI : I ≠ ⊥) (P : Ideal S) :
    factorization (Ideal.map e.toRingHom I) P
      = factorization I (Ideal.comap e.toRingHom P) := by
  classical
  have hf : Function.Injective e.toRingHom := EquivLike.injective e
  have hmapQ : ∀ Q ∈ (factorization I).support,
      Ideal.map e.toRingHom Q ≠ ⊥ := by
    intro Q hQ
    obtain ⟨hQprime, hQ0⟩ := BSD_prime_of_mem_support_factorization_Q hI hQ
    intro h
    have hle : Q ≤ Ideal.comap e.toRingHom ⊥ :=
      Ideal.map_le_iff_le_comap.mp h.le
    rw [Ideal.comap_bot_of_injective _ hf] at hle
    exact hQ0 (by rw [Ideal.zero_eq_bot]; exact le_bot_iff.mp hle)
  have hne : ∀ Q ∈ (factorization I).support,
      Ideal.map e.toRingHom (Q ^ (factorization I Q)) ≠ ⊥ := by
    intro Q hQ
    rw [Ideal.map_pow]
    exact pow_ne_zero _ (by
      have h0 := hmapQ Q hQ
      rwa [← Ideal.zero_eq_bot] at h0)
  have hprime_map : ∀ Q ∈ (factorization I).support,
      Prime (Ideal.map e.toRingHom Q) := by
    intro Q hQ
    obtain ⟨hQprime, hQ0⟩ := BSD_prime_of_mem_support_factorization_Q hI hQ
    have hIP : Q.IsPrime := Ideal.isPrime_of_prime hQprime
    have hIPmap : (Ideal.map e.toRingHom Q).IsPrime := by
      have h1 : Ideal.map e.toRingHom Q
          = Ideal.comap e.symm.toRingHom Q := Ideal.map_comap_of_equiv e
      rw [h1]
      exact Ideal.comap_isPrime _ _
    exact Ideal.prime_of_isPrime (hmapQ Q hQ) hIPmap
  conv_lhs => rw [← BSD_factorization_prod_pow_eq_self_Q hI]
  rw [Finsupp.prod, BSD_ideal_map_prod_Q,
    BSD_factorization_prod_apply_Q _ P _ hne]
  set Q₀ := Ideal.comap e.toRingHom P with hQ₀def
  have hmapQ₀ : Ideal.map e.toRingHom Q₀ = P :=
    Ideal.map_comap_of_surjective e.toRingHom (EquivLike.surjective e) P
  have hterm : ∀ Q ∈ (factorization I).support,
      factorization (Ideal.map e.toRingHom (Q ^ (factorization I Q))) P
        = if Q = Q₀ then factorization I Q else 0 := by
    intro Q hQ
    rw [Ideal.map_pow, factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      BSD_factorization_prime_Q (hprime_map Q hQ), Finsupp.single_apply]
    by_cases hQP : Q = Q₀
    · rw [if_pos hQP, if_pos (by rw [hQP]; exact hmapQ₀), mul_one]
    · rw [if_neg hQP, if_neg (by
        intro h
        apply hQP
        exact BSD_ideal_map_injective_Q e (h.trans hmapQ₀.symm)), mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hQ₀ : Q₀ ∈ (factorization I).support
  · rw [Finset.sum_eq_single Q₀]
    · rw [if_pos rfl]
    · intro Q hQ hQQ₀
      rw [if_neg hQQ₀]
    · intro h
      exact absurd hQ₀ h
  · have h0 : factorization I Q₀ = 0 := Finsupp.notMem_support_iff.mp hQ₀
    rw [h0]
    apply Finset.sum_eq_zero
    intro Q hQ
    rw [if_neg (fun hQQ₀ : Q = Q₀ => hQ₀ (by simpa [hQQ₀] using hQ))]


/-- The algebra map between rings of integers of intermediate
    fields is injective, and its coercion to the big field is the
    field-level algebra map. -/
theorem BSD_algebraMap_OL_injective_Q
    {F : IntermediateField ℚ BSD_KbarQ} [FiniteDimensional ℚ ↥F]
    {M : IntermediateField ↥F BSD_KbarQ} [FiniteDimensional ↥F ↥M] :
    Function.Injective (algebraMap (BSD_OLOf_Q F)
      (BSD_OLOf_Q (M.restrictScalars ℚ))) := by
  intro x y hxy
  have h2 : ((algebraMap (BSD_OLOf_Q F)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) x :
        BSD_OLOf_Q (M.restrictScalars ℚ)) :
        ↥(M.restrictScalars ℚ))
      = ((algebraMap (BSD_OLOf_Q F)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) y :
        BSD_OLOf_Q (M.restrictScalars ℚ)) :
        ↥(M.restrictScalars ℚ)) := by
    rw [hxy]
  have hcoe : ∀ z : BSD_OLOf_Q F,
      ((algebraMap (BSD_OLOf_Q F)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) z :
        BSD_OLOf_Q (M.restrictScalars ℚ)) :
        ↥(M.restrictScalars ℚ))
      = algebraMap ↥F ↥(M.restrictScalars ℚ) (z : ↥F) := fun z => rfl
  rw [hcoe x, hcoe y] at h2
  exact NumberField.RingOfIntegers.coe_injective
    ((algebraMap ↥F ↥(M.restrictScalars ℚ)).injective h2)

/-- (T3): base change of the fractional valuation — the valuation
    at a prime `𝔓` of `M` of a unit coming from `F` is the
    ramification index times the valuation at the prime below. -/
theorem BSD_valuationFracOf_baseChange_Q
    {F : IntermediateField ℚ BSD_KbarQ} [FiniteDimensional ℚ ↥F]
    {M : IntermediateField ↥F BSD_KbarQ} [FiniteDimensional ↥F ↥M]
    [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)]
    (𝔭 : Ideal (BSD_OLOf_Q F)) (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥)
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.LiesOver 𝔭) (h𝔓p : 𝔓.IsPrime)
    (w : (↥F)ˣ) :
    BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
        (Units.map (algebraMap ↥F
          ↥(M.restrictScalars ℚ)).toMonoidHom w)
      = (Ideal.ramificationIdx' 𝔭 𝔓 : ℤ)
        * BSD_valuationFracOf_Q F 𝔭 w := by
  classical
  have hf : Function.Injective (algebraMap (BSD_OLOf_Q F)
      (BSD_OLOf_Q (M.restrictScalars ℚ))) :=
    BSD_algebraMap_OL_injective_Q
  obtain ⟨hz₂, hw⟩ := BSD_presentationOf_spec_Q F w
  have hz₁ : (BSD_presentationOf_Q F w).1 ≠ 0 :=
    BSD_presentationOf_fst_ne_zero_Q F w
  have hcoe : ∀ z : BSD_OLOf_Q F,
      ((algebraMap (BSD_OLOf_Q F)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) z :
        BSD_OLOf_Q (M.restrictScalars ℚ)) :
        ↥(M.restrictScalars ℚ))
      = algebraMap ↥F ↥(M.restrictScalars ℚ) (z : ↥F) := fun z => rfl
  have ha₂ : algebraMap (BSD_OLOf_Q F)
      (BSD_OLOf_Q (M.restrictScalars ℚ))
        (BSD_presentationOf_Q F w).2 ≠ 0 := by
    intro h
    exact hz₂ (hf (h.trans (map_zero _).symm))
  have hwu : ((Units.map (algebraMap ↥F
        ↥(M.restrictScalars ℚ)).toMonoidHom w :
        (↥(M.restrictScalars ℚ))ˣ) :
        ↥(M.restrictScalars ℚ))
      = ((algebraMap (BSD_OLOf_Q F)
          (BSD_OLOf_Q (M.restrictScalars ℚ))
            (BSD_presentationOf_Q F w).1 :
          BSD_OLOf_Q (M.restrictScalars ℚ)) :
          ↥(M.restrictScalars ℚ))
        / ((algebraMap (BSD_OLOf_Q F)
          (BSD_OLOf_Q (M.restrictScalars ℚ))
            (BSD_presentationOf_Q F w).2 :
          BSD_OLOf_Q (M.restrictScalars ℚ)) :
          ↥(M.restrictScalars ℚ)) := by
    have h1 : ((Units.map (algebraMap ↥F
        ↥(M.restrictScalars ℚ)).toMonoidHom w :
        (↥(M.restrictScalars ℚ))ˣ) :
        ↥(M.restrictScalars ℚ))
      = algebraMap ↥F ↥(M.restrictScalars ℚ) (w : ↥F) := rfl
    rw [h1, hcoe, hcoe,
      ← map_div₀ (algebraMap ↥F ↥(M.restrictScalars ℚ)), ← hw]
  have hcomap : Ideal.comap (algebraMap (BSD_OLOf_Q F)
      (BSD_OLOf_Q (M.restrictScalars ℚ))) 𝔓 = 𝔭 := by
    rw [← Ideal.under_def]
    exact h𝔓.over.symm
  have key : ∀ z : BSD_OLOf_Q F, z ≠ 0 →
      factorization (Ideal.span
          {(algebraMap (BSD_OLOf_Q F)
            (BSD_OLOf_Q (M.restrictScalars ℚ)) z)}) 𝔓
        = Ideal.ramificationIdx' 𝔭 𝔓
          * factorization (Ideal.span {z}) 𝔭 := by
    intro z hz
    have hspan : Ideal.span {(algebraMap (BSD_OLOf_Q F)
          (BSD_OLOf_Q (M.restrictScalars ℚ)) z)}
        = Ideal.map (algebraMap (BSD_OLOf_Q F)
            (BSD_OLOf_Q (M.restrictScalars ℚ))) (Ideal.span {z}) := by
      rw [Ideal.map_span, Set.image_singleton]
    have hI : Ideal.span {z} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hz
    have h𝔓0 : 𝔓 ≠ ⊥ := by
      intro h
      rw [h] at hcomap
      rw [Ideal.comap_bot_of_injective _ hf] at hcomap
      exact h𝔭0 hcomap.symm
    rw [hspan, BSD_factorization_map_apply_Q hf hI 𝔓 h𝔓p h𝔓0]
    have hram0 : ∀ Q ∈ (factorization (Ideal.span {z})).support,
        Q ≠ 𝔭 → Ideal.ramificationIdx' Q 𝔓 = 0 := by
      intro Q hQ hQ𝔭
      apply Ideal.ramificationIdx'_of_not_le
      intro hle
      have hle2 : Q ≤ Ideal.comap (algebraMap (BSD_OLOf_Q F)
          (BSD_OLOf_Q (M.restrictScalars ℚ))) 𝔓 :=
        Ideal.map_le_iff_le_comap.mp hle
      rw [hcomap] at hle2
      obtain ⟨hQprime, hQ0⟩ :=
        BSD_prime_of_mem_support_factorization_Q hI hQ
      have hQmax : Q.IsMaximal :=
        (Ideal.isPrime_of_prime hQprime).isMaximal
          (by rwa [Ideal.zero_eq_bot] at hQ0)
      exact hQ𝔭 (hQmax.eq_of_le h𝔭.ne_top hle2)
    by_cases h𝔭s : 𝔭 ∈ (factorization (Ideal.span {z})).support
    · rw [Finset.sum_eq_single 𝔭]
      · exact mul_comm _ _
      · intro Q hQ hQ𝔭
        rw [hram0 Q hQ hQ𝔭, mul_zero]
      · intro h
        exact absurd h𝔭s h
    · have h0 : factorization (Ideal.span {z}) 𝔭 = 0 :=
        Finsupp.notMem_support_iff.mp h𝔭s
      rw [h0, mul_zero]
      apply Finset.sum_eq_zero
      intro Q hQ
      rw [hram0 Q hQ (fun h => h𝔭s (h ▸ hQ)), mul_zero]
  rw [BSD_valuationFracOf_spec_Q (M.restrictScalars ℚ) 𝔓 ha₂ hwu,
    BSD_valuationFracOf_spec_Q F 𝔭 hz₂ hw,
    key _ hz₁, key _ hz₂]
  push_cast
  ring


/-- (T1): valuation transport along `BSD_LfieldEquiv_Q` — the
    Schaefer-side fractional valuation at the transported prime is
    the `Lfield`-side fractional valuation of the transported
    unit. -/
theorem BSD_valuationFrac_transport_Q
    [FiniteDimensional ℚ ↥BSD_Lfield_Q]
    (𝔭 : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) (u : BSD_SchaeferL_Qˣ) :
    BSD_valuationFrac_Q (Ideal.map
        (NumberField.RingOfIntegers.mapRingEquiv
          BSD_LfieldEquiv_Q.toRingEquiv).symm.toRingHom 𝔭) u
      = BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭
          (Units.map BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom u) := by
  classical
  set E := NumberField.RingOfIntegers.mapRingEquiv
    BSD_LfieldEquiv_Q.toRingEquiv with hE
  obtain ⟨hp₂, hp⟩ := BSD_presentation_spec_Q u
  have hp₁ : (BSD_presentation_Q u).1 ≠ 0 :=
    BSD_presentation_fst_ne_zero_Q u
  have hcoe : ∀ z : BSD_SchaeferOL_Q,
      ((E z : BSD_OLOf_Q BSD_Lfield_Q) : ↥BSD_Lfield_Q)
        = BSD_LfieldEquiv_Q (z : BSD_SchaeferL_Q) := fun z => rfl
  have hb' : E (BSD_presentation_Q u).2 ≠ 0 := by
    intro h
    exact hp₂ (EquivLike.injective E (h.trans (map_zero E).symm))
  have hwu : ((Units.map BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom u :
        (↥BSD_Lfield_Q)ˣ) : ↥BSD_Lfield_Q)
      = ((E (BSD_presentation_Q u).1 :
          BSD_OLOf_Q BSD_Lfield_Q) : ↥BSD_Lfield_Q)
        / ((E (BSD_presentation_Q u).2 :
          BSD_OLOf_Q BSD_Lfield_Q) : ↥BSD_Lfield_Q) := by
    have h1 : ((Units.map BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom u :
        (↥BSD_Lfield_Q)ˣ) : ↥BSD_Lfield_Q)
        = BSD_LfieldEquiv_Q (u : BSD_SchaeferL_Q) := rfl
    rw [h1, hcoe, hcoe, ← map_div₀ BSD_LfieldEquiv_Q, ← hp]
  have hcomap : Ideal.comap E.toRingHom 𝔭
      = Ideal.map E.symm.toRingHom 𝔭 :=
    (Ideal.map_comap_of_equiv E.symm).symm
  have key : ∀ z : BSD_SchaeferOL_Q, z ≠ 0 →
      factorization (Ideal.span {E z}) 𝔭
        = factorization (Ideal.span {z})
            (Ideal.map E.symm.toRingHom 𝔭) := by
    intro z hz
    have hI : Ideal.span {z} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hz
    have hspan : Ideal.map E.toRingHom (Ideal.span {z})
        = Ideal.span {E.toRingHom z} := by
      rw [Ideal.map_span, Set.image_singleton]
    show factorization (Ideal.span {E.toRingHom z}) 𝔭
      = factorization (Ideal.span {z})
          (Ideal.map E.symm.toRingHom 𝔭)
    rw [← hspan, BSD_factorization_map_equiv_Q E hI 𝔭, hcomap]
  rw [BSD_valuationFrac_spec_Q _ hp₂ hp,
    BSD_valuationFracOf_spec_Q BSD_Lfield_Q 𝔭 hb' hwu,
    key _ hp₁, key _ hp₂]


/-- The fractional valuation of `1` is `0`. -/
theorem BSD_valuationFracOf_one_Q
    (M : IntermediateField ℚ BSD_KbarQ) [FiniteDimensional ℚ ↥M]
    (𝔓 : Ideal (BSD_OLOf_Q M)) :
    BSD_valuationFracOf_Q M 𝔓 1 = 0 := by
  have h := BSD_valuationFracOf_mul_Q M 𝔓 (1 : (↥M)ˣ) (1 : (↥M)ˣ)
  simp only [mul_one] at h
  omega

/-- The fractional valuation of a product is the sum of the
    fractional valuations. -/
theorem BSD_valuationFracOf_prod_Q
    (M : IntermediateField ℚ BSD_KbarQ) [FiniteDimensional ℚ ↥M]
    (𝔓 : Ideal (BSD_OLOf_Q M)) {ι : Type*} (s : Finset ι)
    (u : ι → (↥M)ˣ) :
    BSD_valuationFracOf_Q M 𝔓 (∏ i ∈ s, u i)
      = ∑ i ∈ s, BSD_valuationFracOf_Q M 𝔓 (u i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [BSD_valuationFracOf_one_Q]
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has,
      BSD_valuationFracOf_mul_Q, ih]

/-- The fractional valuation of a power is the exponent times
    the fractional valuation. -/
theorem BSD_valuationFracOf_pow_Q
    (M : IntermediateField ℚ BSD_KbarQ) [FiniteDimensional ℚ ↥M]
    (𝔓 : Ideal (BSD_OLOf_Q M)) (u : (↥M)ˣ) (n : ℕ) :
    BSD_valuationFracOf_Q M 𝔓 (u ^ n)
      = (n : ℤ) * BSD_valuationFracOf_Q M 𝔓 u := by
  induction n with
  | zero => simp [BSD_valuationFracOf_one_Q]
  | succ k ih =>
    rw [pow_succ, BSD_valuationFracOf_mul_Q, ih]
    push_cast
    ring

/-- The unit of `M.restrictScalars ℚ` corresponding to a unit
    of `M`: the same element. -/
def BSD_unitRestrictScalars_Q
    {F : IntermediateField ℚ BSD_KbarQ}
    {M : IntermediateField ↥F BSD_KbarQ} (u : (↥M)ˣ) :
    (↥(M.restrictScalars ℚ))ˣ :=
  u

/-- (T4): automorphism transport of the fractional valuation —
    the valuation at the transported prime of the transported
    unit is the valuation at the original prime. -/
theorem BSD_valuationFracOf_automorphism_Q
    {F : IntermediateField ℚ BSD_KbarQ} [FiniteDimensional ℚ ↥F]
    {M : IntermediateField ↥F BSD_KbarQ} [FiniteDimensional ↥F ↥M]
    [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)]
    (σ : ↥M ≃ₐ[↥F] ↥M) (𝔔 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (u : (↥M)ˣ) :
    BSD_valuationFracOf_Q (M.restrictScalars ℚ)
        (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv
            σ.toRingEquiv :
          BSD_OLOf_Q (M.restrictScalars ℚ) ≃+*
            BSD_OLOf_Q (M.restrictScalars ℚ)).toRingHom 𝔔)
        (Units.map σ.toRingEquiv.toMonoidHom u)
      = BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔔
          (BSD_unitRestrictScalars_Q u) := by
  classical
  set E := (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv :
    BSD_OLOf_Q (M.restrictScalars ℚ) ≃+*
      BSD_OLOf_Q (M.restrictScalars ℚ)) with hE
  set w : (↥(M.restrictScalars ℚ))ˣ :=
    Units.map σ.toRingEquiv.toMonoidHom u with hw₀
  obtain ⟨hp₂, hp⟩ := BSD_presentationOf_spec_Q (M.restrictScalars ℚ)
    (BSD_unitRestrictScalars_Q u)
  have hp₁ : (BSD_presentationOf_Q (M.restrictScalars ℚ)
      (BSD_unitRestrictScalars_Q u)).1 ≠ 0 :=
    BSD_presentationOf_fst_ne_zero_Q (M.restrictScalars ℚ)
      (BSD_unitRestrictScalars_Q u)
  have hb' : E (BSD_presentationOf_Q (M.restrictScalars ℚ)
      (BSD_unitRestrictScalars_Q u)).2 ≠ 0 :=
    fun h => hp₂ (EquivLike.injective E (h.trans (map_zero E).symm))
  set X : ↥M := (((BSD_presentationOf_Q (M.restrictScalars ℚ)
      (BSD_unitRestrictScalars_Q u)).1 :
      BSD_OLOf_Q (M.restrictScalars ℚ)) :
      ↥(M.restrictScalars ℚ)) with hX₀
  set Y : ↥M := (((BSD_presentationOf_Q (M.restrictScalars ℚ)
      (BSD_unitRestrictScalars_Q u)).2 :
      BSD_OLOf_Q (M.restrictScalars ℚ)) :
      ↥(M.restrictScalars ℚ)) with hY₀
  have hpM : (u : ↥M) = X / Y := hp
  have hwu : (w : ↥(M.restrictScalars ℚ))
      = ((E (BSD_presentationOf_Q (M.restrictScalars ℚ)
            (BSD_unitRestrictScalars_Q u)).1 :
          BSD_OLOf_Q (M.restrictScalars ℚ)) :
          ↥(M.restrictScalars ℚ))
        / ((E (BSD_presentationOf_Q (M.restrictScalars ℚ)
            (BSD_unitRestrictScalars_Q u)).2 :
          BSD_OLOf_Q (M.restrictScalars ℚ)) :
          ↥(M.restrictScalars ℚ)) := by
    have hMeq : σ (u : ↥M) = σ X / σ Y := by
      rw [← map_div₀ σ]
      exact congrArg σ hpM
    exact hMeq
  have hcc : Ideal.comap E.toRingHom
      (Ideal.map E.toRingHom 𝔔) = 𝔔 := by
    have h1 : Ideal.comap E.toRingHom (Ideal.map E.toRingHom 𝔔)
        = Ideal.map E.symm.toRingHom (Ideal.map E.toRingHom 𝔔) :=
      (Ideal.map_comap_of_equiv E.symm).symm
    rw [h1, Ideal.map_map]
    have hcomp : E.symm.toRingHom.comp E.toRingHom
        = RingHom.id _ := by
      ext x
      simp
    rw [hcomp, Ideal.map_id]
  have key : ∀ z : BSD_OLOf_Q (M.restrictScalars ℚ), z ≠ 0 →
      factorization (Ideal.span {E z}) (Ideal.map E.toRingHom 𝔔)
        = factorization (Ideal.span {z}) 𝔔 := by
    intro z hz
    have hI : Ideal.span {z} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hz
    have hspan : Ideal.map E.toRingHom (Ideal.span {z})
        = Ideal.span {(E.toRingHom z)} := by
      rw [Ideal.map_span, Set.image_singleton]
    show factorization (Ideal.span {(E.toRingHom z)})
        (Ideal.map E.toRingHom 𝔔)
      = factorization (Ideal.span {z}) 𝔔
    rw [← hspan, BSD_factorization_map_equiv_Q E hI
      (Ideal.map E.toRingHom 𝔔), hcc]
  rw [BSD_valuationFracOf_spec_Q (M.restrictScalars ℚ)
      (Ideal.map E.toRingHom 𝔔) hb' hwu,
    BSD_valuationFracOf_spec_Q (M.restrictScalars ℚ) 𝔔 hp₂ hp,
    key _ hp₁, key _ hp₂]


/-- Helper: the image of a nonzero ideal under an injective
    algebra map is nonzero. -/
theorem BSD_map_algebraMap_ne_bot_Q
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (hinj : Function.Injective (algebraMap R S))
    (p : Ideal R) (hp0 : p ≠ ⊥) :
    Ideal.map (algebraMap R S) p ≠ ⊥ := by
  intro h
  apply hp0
  apply le_bot_iff.mp
  calc p ≤ Ideal.comap (algebraMap R S) (Ideal.map (algebraMap R S) p) :=
        Ideal.le_comap_of_map_le le_rfl
    _ = ⊥ := by rw [h, Ideal.comap_bot_of_injective _ hinj]

/-- Helper: the algebra map between rings of integers of two
    intermediate fields (inclusion algebra) is injective. -/
theorem BSD_algebraMap_OL_injective_top_Q
    {M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
    {N : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
    [Algebra ↥M ↥N] :
    Function.Injective (algebraMap (NumberField.RingOfIntegers ↥M)
      (NumberField.RingOfIntegers ↥N)) := by
  intro x y h
  have h2 := congrArg (fun w : NumberField.RingOfIntegers ↥N => (w : ↥N)) h
  have h3 : algebraMap ↥M ↥N (x : ↥M) = algebraMap ↥M ↥N (y : ↥M) := h2
  have h4 : (x : ↥M) = (y : ↥M) := (RingHom.injective _) h3
  exact NumberField.RingOfIntegers.coe_injective (K := ↥M) h4

/-- (T3B): base change of the fractional valuation along an
    inclusion of intermediate fields, in the primed (field-level)
    ring-of-integers vocabulary.  The valuation at a prime `𝔔`
    of `𝓞 N` above `𝔓` of `z` viewed in `N` is `e(𝔔/𝔓)` times
    the valuation at `𝔓`. -/
theorem BSD_valuationFracOf_baseChange_top_Q
    {M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
    [FiniteDimensional ↥BSD_Lfield_Q ↥M]
    {N : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
    [FiniteDimensional ↥BSD_Lfield_Q ↥N]
    [FiniteDimensional ℚ ↥BSD_Lfield_Q]
    [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)]
    [FiniteDimensional ℚ ↥(N.restrictScalars ℚ)]
    [Algebra ↥M ↥N] [IsScalarTower ↥BSD_Lfield_Q ↥M ↥N]
    (𝔓 : Ideal (NumberField.RingOfIntegers ↥M)) (h𝔓 : 𝔓.IsPrime)
    (h𝔓0 : 𝔓 ≠ ⊥)
    (𝔔 : Ideal (NumberField.RingOfIntegers ↥N)) (h𝔔 : 𝔔.LiesOver 𝔓)
    (h𝔔p : 𝔔.IsPrime)
    (z : (↥M)ˣ) :
    BSD_valuationFracOf_Q (N.restrictScalars ℚ) 𝔔
        (BSD_unitRestrictScalars_Q
          (Units.map (algebraMap ↥M ↥N).toMonoidHom z))
      = (Ideal.ramificationIdx' 𝔓 𝔔 : ℤ) *
          BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
            (BSD_unitRestrictScalars_Q z) := by
  classical
  haveI : FiniteDimensional ℚ ↥M :=
    FiniteDimensional.trans ℚ ↥BSD_Lfield_Q ↥M
  haveI : FiniteDimensional ℚ ↥N :=
    FiniteDimensional.trans ℚ ↥BSD_Lfield_Q ↥N
  haveI : NumberField ↥M := ⟨⟩
  haveI : NumberField ↥N := ⟨⟩
  have hinj : Function.Injective (algebraMap
      (NumberField.RingOfIntegers ↥M) (NumberField.RingOfIntegers ↥N)) :=
    BSD_algebraMap_OL_injective_top_Q
  obtain ⟨hb, hwu⟩ := BSD_presentationOf_spec_Q (M.restrictScalars ℚ)
    (BSD_unitRestrictScalars_Q z)
  have ha : (BSD_presentationOf_Q (M.restrictScalars ℚ)
      (BSD_unitRestrictScalars_Q z)).1 ≠ 0 :=
    BSD_presentationOf_fst_ne_zero_Q (M.restrictScalars ℚ)
      (BSD_unitRestrictScalars_Q z)
  set a' : NumberField.RingOfIntegers ↥M :=
    (BSD_presentationOf_Q (M.restrictScalars ℚ)
      (BSD_unitRestrictScalars_Q z)).1 with ha'₀
  set b' : NumberField.RingOfIntegers ↥M :=
    (BSD_presentationOf_Q (M.restrictScalars ℚ)
      (BSD_unitRestrictScalars_Q z)).2 with hb'₀
  set A' : NumberField.RingOfIntegers ↥N :=
    algebraMap (NumberField.RingOfIntegers ↥M)
      (NumberField.RingOfIntegers ↥N) a' with hA'
  set B' : NumberField.RingOfIntegers ↥N :=
    algebraMap (NumberField.RingOfIntegers ↥M)
      (NumberField.RingOfIntegers ↥N) b' with hB'
  have ha' : a' ≠ 0 := by
    intro h
    have h0 : (a' : ↥M) = 0 := by
      rw [h]; rfl
    have hne : ((BSD_presentationOf_Q (M.restrictScalars ℚ)
        (BSD_unitRestrictScalars_Q z)).1 :
        ↥(M.restrictScalars ℚ)) ≠ 0 :=
      BSD_OLOf_coe_ne_zero_Q (M.restrictScalars ℚ) ha
    exact hne h0
  have hb' : b' ≠ 0 := by
    intro h
    have h0 : (b' : ↥M) = 0 := by
      rw [h]; rfl
    have hne : ((BSD_presentationOf_Q (M.restrictScalars ℚ)
        (BSD_unitRestrictScalars_Q z)).2 :
        ↥(M.restrictScalars ℚ)) ≠ 0 :=
      BSD_OLOf_coe_ne_zero_Q (M.restrictScalars ℚ) hb
    exact hne h0
  set A₀ : BSD_OLOf_Q (N.restrictScalars ℚ) := A' with hA₀
  set B₀ : BSD_OLOf_Q (N.restrictScalars ℚ) := B' with hB₀
  have hB'0 : B₀ ≠ 0 := by
    intro h
    have h0 : ((B₀ : BSD_OLOf_Q (N.restrictScalars ℚ)) :
        ↥(N.restrictScalars ℚ)) = 0 := by
      rw [h]; rfl
    have h1 : algebraMap ↥M ↥N (b' : ↥M) = 0 := h0
    have h2 : (b' : ↥M) ≠ 0 :=
      BSD_OLOf_coe_ne_zero_Q (M.restrictScalars ℚ) hb
    exact h2 ((RingHom.injective _) (by rw [h1]; simp))
  set X : ↥M := (((BSD_presentationOf_Q (M.restrictScalars ℚ)
      (BSD_unitRestrictScalars_Q z)).1 :
      BSD_OLOf_Q (M.restrictScalars ℚ)) :
      ↥(M.restrictScalars ℚ)) with hX₀
  set Y : ↥M := (((BSD_presentationOf_Q (M.restrictScalars ℚ)
      (BSD_unitRestrictScalars_Q z)).2 :
      BSD_OLOf_Q (M.restrictScalars ℚ)) :
      ↥(M.restrictScalars ℚ)) with hY₀
  have hpM : (z : ↥M) = X / Y := hwu
  have hwu' : ((BSD_unitRestrictScalars_Q
        (Units.map (algebraMap ↥M ↥N).toMonoidHom z) :
        (↥(N.restrictScalars ℚ))ˣ) : ↥(N.restrictScalars ℚ))
      = ((A₀ : BSD_OLOf_Q (N.restrictScalars ℚ)) :
          ↥(N.restrictScalars ℚ))
        / ((B₀ : BSD_OLOf_Q (N.restrictScalars ℚ)) :
          ↥(N.restrictScalars ℚ)) := by
    have htop : algebraMap ↥M ↥N (z : ↥M)
        = ((A' : NumberField.RingOfIntegers ↥N) : ↥N)
          / ((B' : NumberField.RingOfIntegers ↥N) : ↥N) := by
      rw [hpM, map_div₀]
      congr 1
    exact htop
  have key : ∀ y : NumberField.RingOfIntegers ↥M, y ≠ 0 →
      factorization (Ideal.span {(algebraMap
          (NumberField.RingOfIntegers ↥M) (NumberField.RingOfIntegers ↥N) y)}) 𝔔
        = (Ideal.ramificationIdx' 𝔓 𝔔 : ℤ) *
            factorization (Ideal.span {y}) 𝔓 := by
    intro y hy
    have hI : Ideal.span {y} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hy
    have hmap : Ideal.map (algebraMap (NumberField.RingOfIntegers ↥M)
        (NumberField.RingOfIntegers ↥N)) (Ideal.span {y})
        = Ideal.span {(algebraMap (NumberField.RingOfIntegers ↥M)
            (NumberField.RingOfIntegers ↥N) y)} := by
      rw [Ideal.map_span, Set.image_singleton]
    have h𝔔0 : 𝔔 ≠ ⊥ := by
      intro h
      apply h𝔓0
      have h2 : Ideal.comap (algebraMap (NumberField.RingOfIntegers ↥M)
          (NumberField.RingOfIntegers ↥N)) 𝔔 = 𝔓 := by
        rw [← Ideal.under_def]; exact h𝔔.over.symm
      rw [h, Ideal.comap_bot_of_injective _ hinj] at h2
      exact h2.symm
    have hsum := BSD_factorization_map_apply_Q hinj hI 𝔔 h𝔔p h𝔔0
    rw [hmap] at hsum
    rw [hsum]
    have hsupp : ∀ Q ∈ (factorization (Ideal.span {y})).support,
        Q = 𝔓 ∨ Ideal.ramificationIdx' Q 𝔔 = 0 := by
      intro Q hQ
      by_cases hQP : Q = 𝔓
      · exact Or.inl hQP
      · right
        apply Ideal.ramificationIdx'_of_not_le
        intro hle
        apply hQP
        have hQp : Q.IsPrime ∧ Q ≠ ⊥ :=
          ⟨Ideal.isPrime_of_prime
            (BSD_prime_of_mem_support_factorization_Q hI hQ).1,
            (BSD_prime_of_mem_support_factorization_Q hI hQ).2⟩
        have hle2 : Q ≤ Ideal.comap (algebraMap
            (NumberField.RingOfIntegers ↥M)
            (NumberField.RingOfIntegers ↥N)) 𝔔 :=
          Ideal.le_comap_of_map_le hle
        have hcomap : Ideal.comap (algebraMap
            (NumberField.RingOfIntegers ↥M)
            (NumberField.RingOfIntegers ↥N)) 𝔔 = 𝔓 := h𝔔.over.symm
        rw [hcomap] at hle2
        exact (hQp.1.isMaximal hQp.2).eq_of_le h𝔓.ne_top hle2
    rw [Finset.sum_eq_single 𝔓]
    · rw [Nat.cast_mul, mul_comm]
    · intro b hbS hbP
      rcases hsupp b hbS with h | h
      · exact absurd h hbP
      · rw [h]; simp
    · intro hcon
      have : 𝔓 ∈ (factorization (Ideal.span {y})).support ∨
          factorization (Ideal.span {y}) 𝔓 = 0 := by
        by_cases hc : 𝔓 ∈ (factorization (Ideal.span {y})).support
        · exact Or.inl hc
        · exact Or.inr (Finsupp.notMem_support_iff.mp hc)
      rcases this with h | h
      · exact absurd h hcon
      · rw [h]; simp
  rw [BSD_valuationFracOf_spec_Q (N.restrictScalars ℚ) 𝔔 hB'0 hwu',
    BSD_valuationFracOf_spec_Q (M.restrictScalars ℚ) 𝔓 hb hwu]
  show (factorization (Ideal.span {A'}) 𝔔
      - factorization (Ideal.span {B'}) 𝔔 : ℤ)
    = (Ideal.ramificationIdx' 𝔓 𝔔 : ℤ) *
        (factorization (Ideal.span {a'}) 𝔓
          - factorization (Ideal.span {b'}) 𝔓)
  rw [key a' ha', key b' hb']
  ring

/-- Generic flatness of a domain algebra over a Dedekind domain:
torsion vanishes since the algebra map is injective. -/
theorem BSD_flat_of_injective_Q {R S : Type*} [CommRing R] [IsDomain R]
    [IsDedekindDomain R] [CommRing S] [IsDomain S] [Algebra R S]
    (hinj : Function.Injective (algebraMap R S)) : Module.Flat R S := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨⟨r, hr⟩, h⟩ := hx
  have h' : r • x = 0 := h
  rw [Algebra.smul_def] at h'
  have hrne : r ≠ 0 := by
    rwa [mem_nonZeroDivisors_iff_ne_zero] at hr
  have hr0 : algebraMap R S r ≠ 0 := fun h0 =>
    hrne (hinj (by rw [h0, map_zero]))
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact absurd h0 hr0
  · rwa [Submodule.mem_bot]

/-- The algebra map on rings of integers from the base field's ring of
integers is injective (it is the field map on representatives). -/
theorem BSD_algebraMap_OL_base_injective_Q
    {N : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ} :
    Function.Injective (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
      (NumberField.RingOfIntegers ↥N)) := by
  intro x y h
  have h2 := congrArg (fun w : NumberField.RingOfIntegers ↥N => (w : ↥N)) h
  have h3 : (algebraMap ↥BSD_Lfield_Q ↥N (x : ↥BSD_Lfield_Q) : ↥N)
      = (algebraMap ↥BSD_Lfield_Q ↥N (y : ↥BSD_Lfield_Q) : ↥N) := h2
  have h4 := (RingHom.injective _) h3
  exact NumberField.RingOfIntegers.coe_injective h4

open scoped Pointwise in
/-- The orbit point of an ideal under a Galois automorphism is the image
under the induced ring-of-integers equivalence. -/
theorem BSD_smul_ideal_eq_map_Q {N : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
    (σ : ↥N ≃ₐ[↥BSD_Lfield_Q] ↥N) (I : Ideal (NumberField.RingOfIntegers ↥N)) :
    σ • I = Ideal.map
      (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom I := by
  rw [Ideal.pointwise_smul_def]
  congr 1

open scoped Pointwise

/-- The transported unit cancels against its inverse transport. -/
theorem BSD_unit_map_inv_mul_Q
    {N : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
    (σ : ↥N ≃ₐ[↥BSD_Lfield_Q] ↥N) (u : (↥N)ˣ) :
    Units.map (σ⁻¹).toRingEquiv.toMonoidHom
        (Units.map σ.toRingEquiv.toMonoidHom u) = u := by
  apply Units.ext
  rw [Units.coe_map, Units.coe_map]
  show σ.symm (σ (u : ↥N)) = (u : ↥N)
  exact AlgEquiv.symm_apply_apply σ _

/-- (T4) in orbit form: the valuation at `𝔓'` of the `σ`-transport of a
    unit is the valuation at the moved prime `σ⁻¹ • 𝔓'` of the unit. -/
theorem BSD_valuationFracOf_automorphismOrbit_Q
    {N : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
    [FiniteDimensional ↥BSD_Lfield_Q ↥N]
    [FiniteDimensional ℚ ↥BSD_Lfield_Q]
    [FiniteDimensional ℚ ↥(N.restrictScalars ℚ)]
    (σ : ↥N ≃ₐ[↥BSD_Lfield_Q] ↥N)
    (𝔓' : Ideal (NumberField.RingOfIntegers ↥N))
    (u : (↥N)ˣ) :
    BSD_valuationFracOf_Q (N.restrictScalars ℚ) 𝔓'
        (BSD_unitRestrictScalars_Q
          (Units.map σ.toRingEquiv.toMonoidHom u))
      = BSD_valuationFracOf_Q (N.restrictScalars ℚ) (σ⁻¹ • 𝔓')
          (BSD_unitRestrictScalars_Q u) := by
  have h1 := BSD_valuationFracOf_automorphism_Q (F := BSD_Lfield_Q)
    (M := N) σ⁻¹ 𝔓' (Units.map σ.toRingEquiv.toMonoidHom u)
  rw [BSD_unit_map_inv_mul_Q σ u] at h1
  rw [← h1, BSD_smul_ideal_eq_map_Q]
  rfl

/-- Orbit counting, fiber card: for primes `𝔓'`, `𝔓''` over `𝔭` in the
    Galois closure `N`, the fiber of `σ ↦ σ • 𝔓'` over `𝔓''` has
    `ramificationIdx' 𝔭 𝔓' * inertiaDeg 𝔓'` elements (the stabilizer
    cardinality). -/
theorem BSD_card_filter_smul_primesOver_Q
    {N : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
    [FiniteDimensional ↥BSD_Lfield_Q ↥N]
    [FiniteDimensional ℚ ↥BSD_Lfield_Q]
    [FiniteDimensional ℚ ↥(N.restrictScalars ℚ)]
    [NumberField ↥N]
    [IsGaloisGroup (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N) (BSD_OLOf_Q BSD_Lfield_Q)
      (NumberField.RingOfIntegers ↥N)]
    [Module.Finite (BSD_OLOf_Q BSD_Lfield_Q)
      (NumberField.RingOfIntegers ↥N)]
    [Module.Flat (BSD_OLOf_Q BSD_Lfield_Q)
      (NumberField.RingOfIntegers ↥N)]
    (𝔭 : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) (h𝔭 : 𝔭.IsPrime)
    (h𝔭0 : 𝔭 ≠ ⊥)
    (𝔓' : Ideal (NumberField.RingOfIntegers ↥N)) (h𝔓'p : 𝔓'.IsPrime)
    (h𝔓'u : 𝔓'.under (BSD_OLOf_Q BSD_Lfield_Q) = 𝔭)
    (𝔓'' : Ideal (NumberField.RingOfIntegers ↥N))
    (h𝔓'' : 𝔓'' ∈ IsDedekindDomain.primesOverFinset 𝔭
      (NumberField.RingOfIntegers ↥N)) :
    (Finset.univ.filter (fun σ : (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N) =>
      σ • 𝔓' = 𝔓'')).card
      = Ideal.ramificationIdx' 𝔭 𝔓'
        * 𝔓'.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) := by
  classical
  haveI : 𝔭.IsMaximal := h𝔭.isMaximal h𝔭0
  haveI : 𝔓'.IsPrime := h𝔓'p
  haveI : 𝔓'.LiesOver 𝔭 := ⟨h𝔓'u.symm⟩
  have h𝔓''mem : 𝔓''.IsPrime ∧ 𝔓''.LiesOver 𝔭 :=
    (IsDedekindDomain.mem_primesOverFinset_iff h𝔭0 _).mp h𝔓''
  haveI : 𝔓''.IsPrime := h𝔓''mem.1
  haveI : 𝔓''.LiesOver 𝔭 := h𝔓''mem.2
  obtain ⟨τ, hτ⟩ : ∃ τ : (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N), τ • 𝔓' = 𝔓'' :=
    Ideal.exists_smul_eq_of_isGaloisGroup 𝔭 𝔓' 𝔓'' _
  have hcard : (Finset.univ.filter (fun σ : (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N) =>
      σ • 𝔓' = 𝔓'')).card
      = (Finset.univ.filter (fun σ : (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N) =>
      σ • 𝔓' = 𝔓')).card := by
    apply Finset.card_bij (fun σ _ => τ⁻¹ * σ)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [mul_smul, hσ, ← hτ, ← mul_smul, inv_mul_cancel, one_smul]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact ⟨τ * σ, by rw [mul_smul, hσ, hτ], inv_mul_cancel_left τ σ⟩
  rw [hcard]
  have hstab : (Finset.univ.filter (fun σ : (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N) =>
      σ • 𝔓' = 𝔓')).card
      = Nat.card (MulAction.stabilizer (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N) 𝔓') := by
    rw [← Fintype.card_subtype (fun σ : (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N) =>
      σ • 𝔓' = 𝔓'), Nat.card_eq_fintype_card]
    apply Fintype.card_congr
    exact ⟨fun σ => ⟨σ.1, MulAction.mem_stabilizer_iff.mpr σ.2⟩,
      fun σ => ⟨σ.1, MulAction.mem_stabilizer_iff.mp σ.2⟩,
      fun σ => Subtype.ext rfl, fun σ => Subtype.ext rfl⟩
  rw [hstab, Ideal.card_stabilizer_eq 𝔭 𝔓',
    Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭 𝔓'
      (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N),
    Ideal.inertiaDegIn_eq_inertiaDeg 𝔭 𝔓' (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N),
    Ideal.ramificationIdx'_eq_ramificationIdx' 𝔭 𝔓'
      (BSD_map_algebraMap_ne_bot_Q BSD_algebraMap_OL_base_injective_Q
        𝔭 h𝔭0)]

/-- Orbit counting: the sum of the fractional valuation over the Galois
    orbit of `𝔓'` is `e * f` times the sum over all primes over `𝔭`. -/
theorem BSD_sum_inv_smul_valuationFracOf_Q
    {N : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
    [FiniteDimensional ↥BSD_Lfield_Q ↥N]
    [FiniteDimensional ℚ ↥BSD_Lfield_Q]
    [FiniteDimensional ℚ ↥(N.restrictScalars ℚ)]
    [NumberField ↥N]
    [IsGaloisGroup (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N) (BSD_OLOf_Q BSD_Lfield_Q)
      (NumberField.RingOfIntegers ↥N)]
    [Module.Finite (BSD_OLOf_Q BSD_Lfield_Q)
      (NumberField.RingOfIntegers ↥N)]
    [Module.Flat (BSD_OLOf_Q BSD_Lfield_Q)
      (NumberField.RingOfIntegers ↥N)]
    (𝔭 : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) (h𝔭 : 𝔭.IsPrime)
    (h𝔭0 : 𝔭 ≠ ⊥)
    (𝔓' : Ideal (NumberField.RingOfIntegers ↥N)) (h𝔓'p : 𝔓'.IsPrime)
    (h𝔓'u : 𝔓'.under (BSD_OLOf_Q BSD_Lfield_Q) = 𝔭)
    (w : (↥(N.restrictScalars ℚ))ˣ) :
    ∑ σ : (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N),
        BSD_valuationFracOf_Q (N.restrictScalars ℚ) (σ⁻¹ • 𝔓') w
      = ((Ideal.ramificationIdx' 𝔭 𝔓' : ℤ)
          * (𝔓'.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) : ℤ))
        * ∑ 𝔓'' ∈ IsDedekindDomain.primesOverFinset 𝔭
            (NumberField.RingOfIntegers ↥N),
            BSD_valuationFracOf_Q (N.restrictScalars ℚ) 𝔓'' w := by
  classical
  haveI : 𝔭.IsMaximal := h𝔭.isMaximal h𝔭0
  haveI : 𝔓'.IsPrime := h𝔓'p
  haveI : 𝔓'.LiesOver 𝔭 := ⟨h𝔓'u.symm⟩
  have hmaps : ∀ σ : (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N),
      σ • 𝔓' ∈ IsDedekindDomain.primesOverFinset 𝔭
        (NumberField.RingOfIntegers ↥N) := by
    intro σ
    rw [IsDedekindDomain.mem_primesOverFinset_iff h𝔭0]
    exact ⟨inferInstance, inferInstance⟩
  have h1 : ∑ σ : (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N),
        BSD_valuationFracOf_Q (N.restrictScalars ℚ) (σ⁻¹ • 𝔓') w
      = ∑ σ : (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N),
        BSD_valuationFracOf_Q (N.restrictScalars ℚ) (σ • 𝔓') w :=
    Fintype.sum_equiv (Equiv.inv (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N)) _ _
      (fun σ => by simp)
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := IsDedekindDomain.primesOverFinset 𝔭
      (NumberField.RingOfIntegers ↥N))
    (g := fun σ : (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N) => σ • 𝔓')
    (fun σ _ => hmaps σ)
    (fun σ => BSD_valuationFracOf_Q (N.restrictScalars ℚ) (σ • 𝔓') w)
  rw [h1, ← hfib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro 𝔓'' h𝔓''
  trans (∑ σ ∈ Finset.univ.filter (fun σ : (↥N ≃ₐ[↥BSD_Lfield_Q] ↥N) =>
      σ • 𝔓' = 𝔓''), BSD_valuationFracOf_Q (N.restrictScalars ℚ) 𝔓'' w)
  · exact Finset.sum_congr rfl (fun σ hσ => by
      rw [(Finset.mem_filter.mp hσ).2])
  · rw [Finset.sum_const,
      BSD_card_filter_smul_primesOver_Q 𝔭 h𝔭 h𝔭0 𝔓' h𝔓'p h𝔓'u 𝔓'' h𝔓'',
      nsmul_eq_mul, Nat.cast_mul]

/-- **(b2-core) The norm formula.** The fractional valuation at `𝔭` of
the norm of a unit from the finite extension `M` of `↥Lfield` is the
sum over the primes of `𝓞_{M/ℚ}` above `𝔭`, weighted by the inertia
degrees. Proved by Galois descent through the normal closure: both
sides are computed at a prime of the normal closure, the Galois group
permutes the primes above `𝔭` transitively with stabilizer of size
`e · f`, and the fundamental identity in the top extension closes the
count. -/
theorem BSD_valuationFracOf_normOf_Q
    {M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
    [FiniteDimensional ↥BSD_Lfield_Q ↥M]
    [FiniteDimensional ℚ ↥BSD_Lfield_Q]
    [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)]
    (𝔭 : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) (h𝔭 : 𝔭.IsPrime)
    (h𝔭0 : 𝔭 ≠ ⊥) (z : (↥M)ˣ) :
    BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭
        (Units.mk0 (BSD_normOf_Q M (z : ↥M))
          (BSD_normOf_ne_zero_Q M (z : ↥M) (Units.ne_zero z)))
      = ∑ 𝔓 ∈ IsDedekindDomain.primesOverFinset 𝔭
          (BSD_OLOf_Q (M.restrictScalars ℚ)),
        (𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) : ℤ)
          * BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
              (BSD_unitRestrictScalars_Q z) := by
  classical
  haveI : FiniteDimensional ℚ ↥M :=
    FiniteDimensional.trans ℚ ↥BSD_Lfield_Q ↥M
  haveI : FiniteDimensional ℚ ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ) :=
    FiniteDimensional.trans ℚ ↥BSD_Lfield_Q ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)
  haveI : FiniteDimensional ℚ ↥((IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ).restrictScalars ℚ) :=
    FiniteDimensional.trans ℚ ↥BSD_Lfield_Q ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)
  haveI : NumberField ↥M := ⟨⟩
  haveI : NumberField ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ) := ⟨⟩
  haveI : 𝔭.IsPrime := h𝔭
  letI : Algebra ↥M ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ) :=
    (IntermediateField.inclusion
      (IntermediateField.le_normalClosure M)).toRingHom.toAlgebra
  have htow : algebraMap ↥BSD_Lfield_Q ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)
      = (algebraMap ↥M ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)).comp (algebraMap ↥BSD_Lfield_Q ↥M) := by
    have hcoe : ∀ y : ↥M, algebraMap ↥M ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ) y
        = (IntermediateField.inclusion
            (IntermediateField.le_normalClosure M)).toRingHom y :=
      fun y => rfl
    ext x
    simp [hcoe, IntermediateField.coe_inclusion,
      IntermediateField.coe_algebraMap_apply]
  haveI : IsScalarTower ↥BSD_Lfield_Q ↥M ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ) :=
    IsScalarTower.of_algebraMap_eq' htow
  haveI : IsFractionRing (NumberField.RingOfIntegers ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)) ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ) :=
    IsIntegralClosure.isFractionRing_of_finite_extension
      (BSD_OLOf_Q BSD_Lfield_Q) ↥BSD_Lfield_Q ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)
      (NumberField.RingOfIntegers ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ))
  haveI : IsGaloisGroup (↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ) ≃ₐ[↥BSD_Lfield_Q] ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ))
      (BSD_OLOf_Q BSD_Lfield_Q) (NumberField.RingOfIntegers ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)) :=
    IsGaloisGroup.of_isFractionRing _ (BSD_OLOf_Q BSD_Lfield_Q)
      (NumberField.RingOfIntegers ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)) ↥BSD_Lfield_Q ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)
  haveI : Module.Finite (BSD_OLOf_Q BSD_Lfield_Q)
      (NumberField.RingOfIntegers ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)) :=
    IsIntegralClosure.finite (BSD_OLOf_Q BSD_Lfield_Q) ↥BSD_Lfield_Q
      ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)
      (NumberField.RingOfIntegers ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ))
  haveI : Module.Finite (NumberField.RingOfIntegers ↥M)
      (NumberField.RingOfIntegers ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)) :=
    IsIntegralClosure.finite (NumberField.RingOfIntegers ↥M) ↥M
      ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)
      (NumberField.RingOfIntegers ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ))
  have hinjA : Function.Injective (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
      (NumberField.RingOfIntegers ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ))) :=
    BSD_algebraMap_OL_base_injective_Q
  have hinjB : Function.Injective (algebraMap
      (NumberField.RingOfIntegers ↥M) (NumberField.RingOfIntegers ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ))) :=
    BSD_algebraMap_OL_injective_top_Q
  haveI : Module.Flat (BSD_OLOf_Q BSD_Lfield_Q)
      (NumberField.RingOfIntegers ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)) :=
    BSD_flat_of_injective_Q hinjA
  haveI : Module.Flat (NumberField.RingOfIntegers ↥M)
      (NumberField.RingOfIntegers ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)) :=
    BSD_flat_of_injective_Q hinjB
  obtain ⟨𝔓', h𝔓'p, h𝔓'u⟩ :
      ∃ 𝔓' : Ideal (NumberField.RingOfIntegers ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)),
        𝔓'.IsPrime ∧ 𝔓'.under (BSD_OLOf_Q BSD_Lfield_Q) = 𝔭 := by
    have hker : RingHom.ker (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (NumberField.RingOfIntegers ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ))) ≤ 𝔭 := by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp hinjA]
      exact bot_le
    exact Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain 𝔭 hker
  haveI : 𝔓'.IsPrime := h𝔓'p
  haveI : 𝔓'.LiesOver 𝔭 := ⟨h𝔓'u.symm⟩
  set E := Ideal.ramificationIdx' 𝔭 𝔓' with hEdef
  set Ff := 𝔓'.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) with hFfdef
  set d := Module.finrank ↥M ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ) with hddef
  haveI : Module.IsTorsionFree ↥M
      ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ) :=
    DivisionSemiring.to_moduleIsTorsionFree
  have hd : 0 < d := Module.finrank_pos
  have hE : E = 𝔓'.ramificationIdx (BSD_OLOf_Q BSD_Lfield_Q) :=
    Ideal.ramificationIdx'_eq_ramificationIdx' 𝔭 𝔓'
      (BSD_map_algebraMap_ne_bot_Q hinjA 𝔭 h𝔭0)
  have hE0 : E ≠ 0 := by
    rw [hE]
    exact (Ideal.ramificationIdx_pos (BSD_OLOf_Q BSD_Lfield_Q) 𝔓').ne'
  set z₀ : (↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ))ˣ := Units.map
    (IntermediateField.inclusion
      (IntermediateField.le_normalClosure M)).toRingHom.toMonoidHom z
    with hz₀def
  set z₀₀ : (↥((IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ).restrictScalars ℚ))ˣ := BSD_unitRestrictScalars_Q z₀
    with hz₀₀def
  set wM : (↥BSD_Lfield_Q)ˣ := Units.mk0 (BSD_normOf_Q M (z : ↥M))
    (BSD_normOf_ne_zero_Q M (z : ↥M) (Units.ne_zero z)) with hwMdef
  set w₀ : (↥BSD_Lfield_Q)ˣ := Units.mk0 (BSD_normOf_Q (IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ) (z₀ : ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)))
    (BSD_normOf_ne_zero_Q (IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ) (z₀ : ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)) (Units.ne_zero z₀)) with hw₀def
  have hS1 : BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭 w₀
      = (d : ℤ) * BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭 wM := by
    have hnorm : BSD_normOf_Q (IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ) (z₀ : ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ))
        = (BSD_normOf_Q M (z : ↥M)) ^ d :=
      BSD_normOf_inclusion_pow_Q M (IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)
        (IntermediateField.le_normalClosure M) (fun w => rfl) (z : ↥M)
    have hunit : w₀ = wM ^ d := by
      apply Units.ext
      show BSD_normOf_Q (IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ) (z₀ : ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ))
          = ((wM ^ d : (↥BSD_Lfield_Q)ˣ) : ↥BSD_Lfield_Q)
      rw [Units.val_pow_eq_pow_val]
      exact hnorm
    rw [hunit]
    exact BSD_valuationFracOf_pow_Q BSD_Lfield_Q 𝔭 wM d
  set U' : (↥((IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ).restrictScalars ℚ))ˣ := Units.map
    (algebraMap ↥BSD_Lfield_Q
      ↥((IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ).restrictScalars ℚ)).toMonoidHom w₀ with hU'def
  have hS3 : BSD_valuationFracOf_Q ((IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ).restrictScalars ℚ) 𝔓' U'
      = (E : ℤ) * BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭 w₀ :=
    BSD_valuationFracOf_baseChange_Q (M :=
      IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)
      𝔭 h𝔭 h𝔭0 𝔓' ⟨h𝔓'u.symm⟩ h𝔓'p w₀
  have hprod : U' = ∏ σ : (↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ) ≃ₐ[↥BSD_Lfield_Q] ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)),
      BSD_unitRestrictScalars_Q (Units.map σ.toRingEquiv.toMonoidHom z₀) := by
    apply Units.ext
    have hN : algebraMap ↥BSD_Lfield_Q ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)
        (BSD_normOf_Q (IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ) (z₀ : ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)))
        = ∏ σ : (↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ) ≃ₐ[↥BSD_Lfield_Q] ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)), σ (z₀ : ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)) :=
      (Algebra.norm_eq_prod_automorphisms
        (K := ↥BSD_Lfield_Q)
        (L := ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ))
        (z₀ : ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)))
    rw [Units.coe_prod]
    exact hN
  have hS4a : BSD_valuationFracOf_Q ((IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ).restrictScalars ℚ) 𝔓' U'
      = ∑ σ : (↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ) ≃ₐ[↥BSD_Lfield_Q] ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)),
        BSD_valuationFracOf_Q ((IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ).restrictScalars ℚ) 𝔓'
          (BSD_unitRestrictScalars_Q
            (Units.map σ.toRingEquiv.toMonoidHom z₀)) := by
    rw [hprod]
    exact BSD_valuationFracOf_prod_Q
      ((IntermediateField.normalClosure ↥BSD_Lfield_Q M
        BSD_KbarQ).restrictScalars ℚ) 𝔓' Finset.univ _
  have hT4 : ∀ σ : (↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
        BSD_KbarQ) ≃ₐ[↥BSD_Lfield_Q]
        ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)),
      BSD_valuationFracOf_Q
          ((IntermediateField.normalClosure ↥BSD_Lfield_Q M
            BSD_KbarQ).restrictScalars ℚ) 𝔓'
          (BSD_unitRestrictScalars_Q
            (Units.map σ.toRingEquiv.toMonoidHom z₀))
        = BSD_valuationFracOf_Q
            ((IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ).restrictScalars ℚ) (σ⁻¹ • 𝔓') z₀₀ :=
    fun σ => BSD_valuationFracOf_automorphismOrbit_Q σ 𝔓' z₀
  have hOC : ∑ σ : (↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
        BSD_KbarQ) ≃ₐ[↥BSD_Lfield_Q]
        ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)),
        BSD_valuationFracOf_Q
          ((IntermediateField.normalClosure ↥BSD_Lfield_Q M
            BSD_KbarQ).restrictScalars ℚ) (σ⁻¹ • 𝔓') z₀₀
      = ((E : ℤ) * (Ff : ℤ)) * ∑ 𝔓'' ∈ IsDedekindDomain.primesOverFinset 𝔭
          (NumberField.RingOfIntegers
            ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)),
          BSD_valuationFracOf_Q
            ((IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ).restrictScalars ℚ) 𝔓'' z₀₀ :=
    BSD_sum_inv_smul_valuationFracOf_Q 𝔭 h𝔭 h𝔭0 𝔓' h𝔓'p h𝔓'u z₀₀
  haveI : 𝔭.IsMaximal := h𝔭.isMaximal h𝔭0
  -- (d) Descent: group the primes of `N₀` over `𝔭` by their contraction
  -- to `M`; the fiber over `𝔓` is the set of primes over `𝔓`, and the
  -- fundamental identity in `N₀/M` closes the count.
  have hmapsM : ∀ 𝔓'' ∈ IsDedekindDomain.primesOverFinset 𝔭
        (NumberField.RingOfIntegers
          ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)),
      𝔓''.under (NumberField.RingOfIntegers ↥M)
        ∈ IsDedekindDomain.primesOverFinset 𝔭
          (NumberField.RingOfIntegers ↥M) := by
    intro 𝔓'' h𝔓''
    have hmem : 𝔓''.IsPrime ∧ 𝔓''.LiesOver 𝔭 :=
      (IsDedekindDomain.mem_primesOverFinset_iff h𝔭0 _).mp h𝔓''
    haveI : 𝔓''.IsPrime := hmem.1
    haveI : 𝔓''.LiesOver 𝔭 := hmem.2
    rw [IsDedekindDomain.mem_primesOverFinset_iff h𝔭0]
    exact ⟨inferInstance, ⟨by rw [Ideal.under_under]; exact hmem.2.over⟩⟩
  have hfibersum : ∀ 𝔓 ∈ IsDedekindDomain.primesOverFinset 𝔭
        (NumberField.RingOfIntegers ↥M),
      (Ff : ℤ) * ∑ 𝔓'' ∈ (IsDedekindDomain.primesOverFinset 𝔭
          (NumberField.RingOfIntegers
            ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ))).filter
          (fun 𝔓'' => 𝔓''.under (NumberField.RingOfIntegers ↥M) = 𝔓),
          BSD_valuationFracOf_Q
            ((IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ).restrictScalars ℚ) 𝔓'' z₀₀
        = (d : ℤ) * ((𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) : ℤ)
          * BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
              (BSD_unitRestrictScalars_Q z)) := by
    intro 𝔓 h𝔓
    have h𝔓mem : 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 :=
      (IsDedekindDomain.mem_primesOverFinset_iff h𝔭0 _).mp h𝔓
    have h𝔓p : 𝔓.IsPrime := h𝔓mem.1
    haveI : 𝔓.IsPrime := h𝔓p
    haveI : 𝔓.LiesOver 𝔭 := h𝔓mem.2
    have h𝔓0 : 𝔓 ≠ ⊥ := by
      intro h
      apply h𝔭0
      have hinj : Function.Injective (algebraMap
          (BSD_OLOf_Q BSD_Lfield_Q) (NumberField.RingOfIntegers ↥M)) :=
        BSD_algebraMap_OL_base_injective_Q
      have h2 : 𝔓.under (BSD_OLOf_Q BSD_Lfield_Q) = ⊥ := by
        rw [h]
        exact Ideal.comap_bot_of_injective _ hinj
      rw [← h𝔓mem.2.over] at h2
      exact h2
    haveI : 𝔓.IsMaximal := h𝔓p.isMaximal h𝔓0
    have hfiberM : (IsDedekindDomain.primesOverFinset 𝔭
          (NumberField.RingOfIntegers
            ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ))).filter
          (fun 𝔓'' => 𝔓''.under (NumberField.RingOfIntegers ↥M) = 𝔓)
        = IsDedekindDomain.primesOverFinset 𝔓
          (NumberField.RingOfIntegers
            ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ)) := by
      ext 𝔓''
      simp only [Finset.mem_filter]
      rw [IsDedekindDomain.mem_primesOverFinset_iff h𝔭0,
        IsDedekindDomain.mem_primesOverFinset_iff h𝔓0]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, hund⟩
        exact ⟨hp1, ⟨hund.symm⟩⟩
      · rintro ⟨hp1, hp2⟩
        refine ⟨⟨hp1, ⟨?_⟩⟩, hp2.over.symm⟩
        rw [← Ideal.under_under (B := NumberField.RingOfIntegers ↥M) 𝔓'',
          ← hp2.over]
        exact h𝔓mem.2.over
    have hterm : ∀ 𝔓'' ∈ (IsDedekindDomain.primesOverFinset 𝔭
          (NumberField.RingOfIntegers
            ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ))).filter
          (fun 𝔓'' => 𝔓''.under (NumberField.RingOfIntegers ↥M) = 𝔓),
        BSD_valuationFracOf_Q
            ((IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ).restrictScalars ℚ) 𝔓'' z₀₀
          = (Ideal.ramificationIdx' 𝔓 𝔓'' : ℤ)
            * BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
                (BSD_unitRestrictScalars_Q z) := by
      intro 𝔓'' h𝔓''
      have h𝔓''mem : 𝔓''.IsPrime ∧ 𝔓''.LiesOver 𝔭 :=
        (IsDedekindDomain.mem_primesOverFinset_iff h𝔭0 _).mp
          (Finset.mem_filter.mp h𝔓'').1
      have h𝔓''L : 𝔓''.LiesOver 𝔓 :=
        ⟨(Finset.mem_filter.mp h𝔓'').2.symm⟩
      exact BSD_valuationFracOf_baseChange_top_Q 𝔓 h𝔓p h𝔓0 𝔓''
        h𝔓''L h𝔓''mem.1 z
    have hsum : ∑ 𝔓'' ∈ (IsDedekindDomain.primesOverFinset 𝔭
          (NumberField.RingOfIntegers
            ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ))).filter
          (fun 𝔓'' => 𝔓''.under (NumberField.RingOfIntegers ↥M) = 𝔓),
          BSD_valuationFracOf_Q
            ((IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ).restrictScalars ℚ) 𝔓'' z₀₀
        = (∑ 𝔓'' ∈ (IsDedekindDomain.primesOverFinset 𝔭
            (NumberField.RingOfIntegers
              ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
                BSD_KbarQ))).filter
            (fun 𝔓'' => 𝔓''.under (NumberField.RingOfIntegers ↥M) = 𝔓),
            (Ideal.ramificationIdx' 𝔓 𝔓'' : ℤ))
          * BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
              (BSD_unitRestrictScalars_Q z) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl hterm
    have hFI : ∑ 𝔓'' ∈ IsDedekindDomain.primesOverFinset 𝔓
          (NumberField.RingOfIntegers
            ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)),
          Ideal.ramificationIdx' 𝔓 𝔓'' * Ideal.inertiaDeg' 𝔓 𝔓'' = d :=
      Ideal.sum_ramification_inertia
        (NumberField.RingOfIntegers
          ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ))
        ↥M ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)
        h𝔓0
    have htermℕ : ∀ 𝔓'' ∈ IsDedekindDomain.primesOverFinset 𝔓
          (NumberField.RingOfIntegers
            ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)),
        Ff * Ideal.ramificationIdx' 𝔓 𝔓''
          = 𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q)
            * (𝔓''.ramificationIdx (NumberField.RingOfIntegers ↥M)
              * 𝔓''.inertiaDeg (NumberField.RingOfIntegers ↥M)) := by
      intro 𝔓'' h𝔓''
      have h𝔓''mem : 𝔓''.IsPrime ∧ 𝔓''.LiesOver 𝔓 :=
        (IsDedekindDomain.mem_primesOverFinset_iff h𝔓0 _).mp h𝔓''
      haveI : 𝔓''.IsPrime := h𝔓''mem.1
      haveI : 𝔓''.LiesOver 𝔓 := h𝔓''mem.2
      haveI : 𝔓''.LiesOver 𝔭 := ⟨by
        rw [← Ideal.under_under (B := NumberField.RingOfIntegers ↥M) 𝔓'',
          ← h𝔓''mem.2.over]; exact h𝔓mem.2.over⟩
      have he : Ideal.ramificationIdx' 𝔓 𝔓''
          = 𝔓''.ramificationIdx (NumberField.RingOfIntegers ↥M) :=
        Ideal.ramificationIdx'_eq_ramificationIdx' 𝔓 𝔓''
          (BSD_map_algebraMap_ne_bot_Q hinjB 𝔓 h𝔓0)
      have hf : 𝔓''.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) = Ff :=
        Ideal.inertiaDeg_eq_of_isGaloisGroup 𝔭 𝔓'' 𝔓'
          (↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)
            ≃ₐ[↥BSD_Lfield_Q]
            ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ))
      have htower : 𝔓''.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q)
          = 𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q)
            * 𝔓''.inertiaDeg (NumberField.RingOfIntegers ↥M) :=
        Ideal.inertiaDeg_tower 𝔓 𝔓''
      rw [he, ← hf, htower]; ring
    have hkeyℕ : Ff * (∑ 𝔓'' ∈ (IsDedekindDomain.primesOverFinset 𝔭
          (NumberField.RingOfIntegers
            ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ))).filter
          (fun 𝔓'' => 𝔓''.under (NumberField.RingOfIntegers ↥M) = 𝔓),
          Ideal.ramificationIdx' 𝔓 𝔓'')
        = d * 𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) := by
      rw [hfiberM]
      calc Ff * ∑ 𝔓'' ∈ IsDedekindDomain.primesOverFinset 𝔓
              (NumberField.RingOfIntegers
                ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
                  BSD_KbarQ)), Ideal.ramificationIdx' 𝔓 𝔓''
          = ∑ 𝔓'' ∈ IsDedekindDomain.primesOverFinset 𝔓
              (NumberField.RingOfIntegers
                ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
                  BSD_KbarQ)), (Ff * Ideal.ramificationIdx' 𝔓 𝔓'') := by
            rw [Finset.mul_sum]
        _ = ∑ 𝔓'' ∈ IsDedekindDomain.primesOverFinset 𝔓
              (NumberField.RingOfIntegers
                ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
                  BSD_KbarQ)),
              (𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q)
                * (𝔓''.ramificationIdx (NumberField.RingOfIntegers ↥M)
                  * 𝔓''.inertiaDeg (NumberField.RingOfIntegers ↥M))) :=
            Finset.sum_congr rfl htermℕ
        _ = 𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q)
              * ∑ 𝔓'' ∈ IsDedekindDomain.primesOverFinset 𝔓
                (NumberField.RingOfIntegers
                  ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
                    BSD_KbarQ)),
                (𝔓''.ramificationIdx (NumberField.RingOfIntegers ↥M)
                  * 𝔓''.inertiaDeg (NumberField.RingOfIntegers ↥M)) := by
            rw [Finset.mul_sum]
        _ = 𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) * d := by
            congr 1
            rw [← hFI]
            apply Finset.sum_congr rfl
            intro 𝔓'' h𝔓''
            have h𝔓''mem : 𝔓''.IsPrime ∧ 𝔓''.LiesOver 𝔓 :=
              (IsDedekindDomain.mem_primesOverFinset_iff h𝔓0 _).mp h𝔓''
            haveI : 𝔓''.IsPrime := h𝔓''mem.1
            haveI : 𝔓''.LiesOver 𝔓 := h𝔓''mem.2
            have h𝔓''0 : 𝔓'' ≠ ⊥ := by
              intro h
              apply h𝔓0
              have h2 : 𝔓''.under (NumberField.RingOfIntegers ↥M) = ⊥ := by
                rw [h]
                exact Ideal.comap_bot_of_injective _ hinjB
              rw [← h𝔓''mem.2.over] at h2
              exact h2
            haveI : 𝔓''.IsMaximal := h𝔓''mem.1.isMaximal h𝔓''0
            rw [Ideal.ramificationIdx'_eq_ramificationIdx' 𝔓 𝔓''
              (BSD_map_algebraMap_ne_bot_Q hinjB 𝔓 h𝔓0),
              Ideal.inertiaDeg'_eq_inertiaDeg]
        _ = d * 𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) := by ring
    have hkey : (Ff : ℤ) * (∑ 𝔓'' ∈ (IsDedekindDomain.primesOverFinset 𝔭
          (NumberField.RingOfIntegers
            ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ))).filter
          (fun 𝔓'' => 𝔓''.under (NumberField.RingOfIntegers ↥M) = 𝔓),
          (Ideal.ramificationIdx' 𝔓 𝔓'' : ℤ))
        = (d : ℤ) * (𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) : ℤ) := by
      exact_mod_cast hkeyℕ
    rw [hsum, ← mul_assoc, hkey]
    exact mul_assoc _ _ _
  have hDesc : (Ff : ℤ) * ∑ 𝔓'' ∈ IsDedekindDomain.primesOverFinset 𝔭
        (NumberField.RingOfIntegers
          ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M BSD_KbarQ)),
        BSD_valuationFracOf_Q
          ((IntermediateField.normalClosure ↥BSD_Lfield_Q M
            BSD_KbarQ).restrictScalars ℚ) 𝔓'' z₀₀
      = (d : ℤ) * ∑ 𝔓 ∈ IsDedekindDomain.primesOverFinset 𝔭
          (NumberField.RingOfIntegers ↥M),
          (𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) : ℤ)
            * BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
                (BSD_unitRestrictScalars_Q z) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s :=
        IsDedekindDomain.primesOverFinset 𝔭
          (NumberField.RingOfIntegers
            ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ)))
      (t := IsDedekindDomain.primesOverFinset 𝔭
        (NumberField.RingOfIntegers ↥M))
      (g := fun 𝔓'' => 𝔓''.under (NumberField.RingOfIntegers ↥M))
      hmapsM (fun 𝔓'' => BSD_valuationFracOf_Q
        ((IntermediateField.normalClosure ↥BSD_Lfield_Q M
          BSD_KbarQ).restrictScalars ℚ) 𝔓'' z₀₀)
    calc (Ff : ℤ) * ∑ 𝔓'' ∈ IsDedekindDomain.primesOverFinset 𝔭
          (NumberField.RingOfIntegers
            ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ)), BSD_valuationFracOf_Q
            ((IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ).restrictScalars ℚ) 𝔓'' z₀₀
        = (Ff : ℤ) * ∑ 𝔓 ∈ IsDedekindDomain.primesOverFinset 𝔭
            (NumberField.RingOfIntegers ↥M),
            ∑ 𝔓'' ∈ (IsDedekindDomain.primesOverFinset 𝔭
              (NumberField.RingOfIntegers
                ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
                  BSD_KbarQ))).filter
              (fun 𝔓'' => 𝔓''.under (NumberField.RingOfIntegers ↥M) = 𝔓),
              BSD_valuationFracOf_Q
                ((IntermediateField.normalClosure ↥BSD_Lfield_Q M
                  BSD_KbarQ).restrictScalars ℚ) 𝔓'' z₀₀ := by
          rw [hfib]
      _ = ∑ 𝔓 ∈ IsDedekindDomain.primesOverFinset 𝔭
            (NumberField.RingOfIntegers ↥M),
            (Ff : ℤ) * ∑ 𝔓'' ∈ (IsDedekindDomain.primesOverFinset 𝔭
              (NumberField.RingOfIntegers
                ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
                  BSD_KbarQ))).filter
              (fun 𝔓'' => 𝔓''.under (NumberField.RingOfIntegers ↥M) = 𝔓),
              BSD_valuationFracOf_Q
                ((IntermediateField.normalClosure ↥BSD_Lfield_Q M
                  BSD_KbarQ).restrictScalars ℚ) 𝔓'' z₀₀ :=
          Finset.mul_sum _ _ _
      _ = ∑ 𝔓 ∈ IsDedekindDomain.primesOverFinset 𝔭
            (NumberField.RingOfIntegers ↥M),
            (d : ℤ) * ((𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) : ℤ)
              * BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
                  (BSD_unitRestrictScalars_Q z)) :=
          Finset.sum_congr rfl (fun 𝔓 h𝔓 => hfibersum 𝔓 h𝔓)
      _ = (d : ℤ) * ∑ 𝔓 ∈ IsDedekindDomain.primesOverFinset 𝔭
            (NumberField.RingOfIntegers ↥M),
            (𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) : ℤ)
              * BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
                  (BSD_unitRestrictScalars_Q z) :=
          (Finset.mul_sum _ _ _).symm
  -- (e) Combine the five steps and cancel `E * d`.
  have hEd : (E : ℤ) * (d : ℤ) ≠ 0 := by
    have hE0' : (E : ℤ) ≠ 0 := by exact_mod_cast hE0
    have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    exact mul_ne_zero hE0' hd'
  have hfin : (E : ℤ) * ((d : ℤ) * BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭 wM)
      = (E : ℤ) * ((d : ℤ) * ∑ 𝔓 ∈ IsDedekindDomain.primesOverFinset 𝔭
          (NumberField.RingOfIntegers ↥M),
          (𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) : ℤ)
            * BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
                (BSD_unitRestrictScalars_Q z)) := by
    calc (E : ℤ) * ((d : ℤ) * BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭 wM)
        = (E : ℤ) * BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭 w₀ := by
          rw [← hS1]
      _ = BSD_valuationFracOf_Q
            ((IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ).restrictScalars ℚ) 𝔓' U' := hS3.symm
      _ = ∑ σ : (↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
            BSD_KbarQ) ≃ₐ[↥BSD_Lfield_Q]
            ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ)), BSD_valuationFracOf_Q
              ((IntermediateField.normalClosure ↥BSD_Lfield_Q M
                BSD_KbarQ).restrictScalars ℚ) 𝔓'
              (BSD_unitRestrictScalars_Q
                (Units.map σ.toRingEquiv.toMonoidHom z₀)) := hS4a
      _ = ∑ σ : (↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
            BSD_KbarQ) ≃ₐ[↥BSD_Lfield_Q]
            ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
              BSD_KbarQ)), BSD_valuationFracOf_Q
              ((IntermediateField.normalClosure ↥BSD_Lfield_Q M
                BSD_KbarQ).restrictScalars ℚ) (σ⁻¹ • 𝔓') z₀₀ :=
          Finset.sum_congr rfl (fun σ _ => hT4 σ)
      _ = ((E : ℤ) * (Ff : ℤ)) * ∑ 𝔓'' ∈ IsDedekindDomain.primesOverFinset
            𝔭 (NumberField.RingOfIntegers
              ↥(IntermediateField.normalClosure ↥BSD_Lfield_Q M
                BSD_KbarQ)), BSD_valuationFracOf_Q
              ((IntermediateField.normalClosure ↥BSD_Lfield_Q M
                BSD_KbarQ).restrictScalars ℚ) 𝔓'' z₀₀ := hOC
      _ = (E : ℤ) * ((d : ℤ) * ∑ 𝔓 ∈ IsDedekindDomain.primesOverFinset 𝔭
            (NumberField.RingOfIntegers ↥M),
            (𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) : ℤ)
              * BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
                  (BSD_unitRestrictScalars_Q z)) := by
          rw [mul_assoc, hDesc]
  have hfin2 : ((E : ℤ) * (d : ℤ)) * BSD_valuationFracOf_Q BSD_Lfield_Q
        𝔭 wM
      = ((E : ℤ) * (d : ℤ)) * ∑ 𝔓 ∈ IsDedekindDomain.primesOverFinset 𝔭
          (NumberField.RingOfIntegers ↥M),
          (𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) : ℤ)
            * BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
                (BSD_unitRestrictScalars_Q z) := by
    simpa only [← mul_assoc] using hfin
  have hgoal : BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭 wM
      = ∑ 𝔓 ∈ IsDedekindDomain.primesOverFinset 𝔭
          (NumberField.RingOfIntegers ↥M),
          (𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) : ℤ)
            * BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
                (BSD_unitRestrictScalars_Q z) :=
    mul_left_cancel₀ hEd hfin2
  exact hgoal

/-- **(b2-core), banked subtype form.** The fractional valuation at
    `𝔭` of the norm of a unit from `M` is the sum over the subtype of
    primes of `𝓞_M` over `𝔭`, weighted by the inertia degrees. -/
theorem BSD_valuationFracOf_normOf_subtype_Q
    {M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
    [FiniteDimensional ↥BSD_Lfield_Q ↥M]
    [FiniteDimensional ℚ ↥BSD_Lfield_Q]
    [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)] [NumberField ↥M]
    (𝔭 : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) (h𝔭 : 𝔭.IsPrime)
    (h𝔭0 : 𝔭 ≠ ⊥) [𝔭.IsMaximal] (z : (↥M)ˣ) :
    BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭
        (Units.mk0 (BSD_normOf_Q M (z : ↥M))
          (BSD_normOf_ne_zero_Q M (z : ↥M) (Units.ne_zero z)))
      = ∑ 𝔓 : 𝔭.primesOver (NumberField.RingOfIntegers ↥M),
        (𝔓.1.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) : ℤ)
          * BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓.1
              (BSD_unitRestrictScalars_Q z) := by
  haveI : 𝔭.IsMaximal := h𝔭.isMaximal h𝔭0
  rw [BSD_valuationFracOf_normOf_Q 𝔭 h𝔭 h𝔭0 z, ← Finset.sum_attach]
  apply Fintype.sum_equiv
    ⟨fun 𝔓 => ⟨𝔓.1, (IsDedekindDomain.mem_primesOverFinset_iff h𝔭0 _).mp
        𝔓.2⟩,
      fun 𝔓 => ⟨𝔓.1, (IsDedekindDomain.mem_primesOverFinset_iff h𝔭0 _).mpr
        𝔓.2⟩,
      fun 𝔓 => Subtype.ext rfl, fun 𝔓 => Subtype.ext rfl⟩
  intro 𝔓
  rfl

end Towers.BSD
