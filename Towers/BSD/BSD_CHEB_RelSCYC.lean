import Towers.BSD.BSD_KolyvaginGrounding
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev

namespace Towers.BSD

open scoped NumberField Pointwise

/-- **CHEB (R1)-a — relative S-CYC wrapper (abstract-field form).**

For every finite Galois extension `L / K` of number fields and every
`τ ∈ Gal(L / K)`, there exist a prime `𝔭` of `𝓞 K` and a prime `𝔓`
of `𝓞 L` above it, unramified in `L`
(`𝔓.ramificationIdx (𝓞 K) = 1`), such that `τ` is *exactly* the
arithmetic Frobenius at `𝔓` over `K` (`s = 1`: no odd-power
bookkeeping). This is clauses 1–2 of (R1)
(`SCOPE-R1-RECORD-2026-12-31` §1) in abstract-field form — 3c-0's
`BSD_CHEB_s_cyc` is the special case `K = BSD_K43` with the weaker
odd-power/stabilizer conclusion; here the base is a general number
field, so the statement instantiates at `(↥M, ↥N₀)` exactly as the
β2 trace's step T2 consumes it (Lane C audit,
`AUDIT-VAN-EQUIVALENCE-RECORD-2026-12-31` §2). The stabilizer
membership of clause 2 is the `IsArithFrobAt` conclusion read
through `IsArithFrobAt.mem_stabilizer`, included as the last
conjunct.

Derived from the vendored TauCeti Chebotarev density theorem
(`NumberField.Chebotarev.infinite_frobeniusPrimeSet`,
`TauCetiVendored/TauCeti/NumberTheory/Chebotarev/Density/Chebotarev.lean`,
Apache 2.0, Tau Ceti contributors; vendored in-tree 2026-12-24,
admitted as a citable input by David's ruling 2026-12-31). The
vendored tree is read-only; this wrapper is the only new code. -/
theorem BSD_CHEB_rel_s_cyc {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (τ : L ≃ₐ[K] L) :
    ∃ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime ∧
      ∃ 𝔓 : Ideal (𝓞 L), 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧
        𝔓.ramificationIdx (𝓞 K) = 1 ∧
        IsArithFrobAt (𝓞 K) τ 𝔓 ∧
        τ ∈ MulAction.stabilizer (L ≃ₐ[K] L) 𝔓 := by
  obtain ⟨𝔭, h𝔭⟩ := (NumberField.Chebotarev.infinite_frobeniusPrimeSet K L
    (ConjClasses.mk τ)).nonempty
  obtain ⟨Q, hQ⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔭
  have hprime : Q.1.IsPrime := Q.2.1
  have hlies : Q.1.LiesOver 𝔭.asIdeal := Q.2.2
  haveI : Q.1.IsPrime := hprime
  haveI : Q.1.LiesOver 𝔭.asIdeal := hlies
  have hun : Algebra.IsUnramifiedAt (𝓞 K) Q.1 :=
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet h𝔭 Q.1
  refine ⟨𝔭.asIdeal, 𝔭.isPrime, Q.1, hprime, hlies, ?_, hQ, hQ.mem_stabilizer⟩
  haveI : Algebra.IsUnramifiedAt (𝓞 K) Q.1 := hun
  exact Ideal.ramificationIdx_eq_one Q.1 (𝓞 K)

/-- The fixing subgroup of an infimum of intermediate fields is the
supremum of the fixing subgroups (the Galois correspondence read on
infima). Auxiliary for `BSD_CHEB_gluing`. -/
private theorem fixingSubgroup_inf {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] {K L : IntermediateField F E} :
    (K ⊓ L).fixingSubgroup = K.fixingSubgroup ⊔ L.fixingSubgroup := by
  have h : IsGalois.intermediateFieldEquivSubgroup (K ⊓ L)
      = IsGalois.intermediateFieldEquivSubgroup K
        ⊓ IsGalois.intermediateFieldEquivSubgroup L := map_inf _ K L
  rw [← IsGalois.ofDual_intermediateFieldEquivSubgroup_apply,
    ← IsGalois.ofDual_intermediateFieldEquivSubgroup_apply,
    ← IsGalois.ofDual_intermediateFieldEquivSubgroup_apply, h]
  rfl

section Gluing

variable {F E : Type*} [Field F] [Field E]
  [Algebra F E] [FiniteDimensional F E]
  [IsGalois F E] (K L : IntermediateField F E) [Normal F K] [Normal F L]

/-- **CHEB (R1)-b, gluing step.** Let `E / F` be a finite Galois
extension and `K L` normal intermediate fields. Automorphisms
`τK ∈ Gal(K / F)`, `τL ∈ Gal(L / F)` that agree pointwise on
`K ⊓ L` glue to an automorphism of the whole field: there is
`σ ∈ Gal(E / F)` restricting to `τK` on `K` and to `τL` on `L`.

This is the class-gluing over `AlgEquiv.restrictNormalHomSupProd`
of `SCOPE-R1-RECORD-2026-12-31` §2, at element level: the proof
lifts `τK`, corrects the lift on the `L`-side by an element of
`(K ⊓ L).fixingSubgroup = K.fixingSubgroup ⊔ L.fixingSubgroup`
(the two factors are kernels of the restriction maps), and reads
the correction off in the `L`-kernel. -/
theorem BSD_CHEB_gluing (τK : Gal(K/F)) (τL : Gal(L/F))
    (h : ∀ x : ↥(K ⊓ L),
      (τK ⟨x.1, x.2.1⟩ : E) = (τL ⟨x.1, x.2.2⟩ : E)) :
    ∃ σ : Gal(E/F), AlgEquiv.restrictNormalHom K σ = τK ∧
      AlgEquiv.restrictNormalHom L σ = τL := by
  obtain ⟨x₀, hx₀⟩ := AlgEquiv.restrictNormalHom_surjective E τK
  obtain ⟨y₀, hy₀⟩ := AlgEquiv.restrictNormalHom_surjective E τL
  -- The two lifts agree pointwise on `K ⊓ L`.
  have hpt : ∀ x : ↥(K ⊓ L), y₀ (x : E) = x₀ (x : E) := by
    intro x
    have e1 : (τL ⟨x.1, x.2.2⟩ : E) = y₀ (x : E) := by
      have h1 := AlgEquiv.restrictNormalHom_apply L y₀ ⟨x.1, x.2.2⟩
      rwa [hy₀] at h1
    have e2 : (τK ⟨x.1, x.2.1⟩ : E) = x₀ (x : E) := by
      have h2 := AlgEquiv.restrictNormalHom_apply K x₀ ⟨x.1, x.2.1⟩
      rwa [hx₀] at h2
    rw [← e1, ← h, e2]
  -- Hence `x₀⁻¹ * y₀` fixes `K ⊓ L` pointwise.
  have hd : x₀⁻¹ * y₀ ∈ (K ⊓ L).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [AlgEquiv.mul_apply, hpt ⟨x, hx⟩]
    exact AlgEquiv.symm_apply_apply x₀ x
  -- Split it along the two kernels; `K.fixingSubgroup` is a kernel,
  -- hence normal.
  haveI : K.fixingSubgroup.Normal := by
    rw [← IntermediateField.restrictNormalHom_ker]
    exact MonoidHom.normal_ker _
  rw [fixingSubgroup_inf] at hd
  obtain ⟨hk, hhk, hl, hhl, hdecomp⟩ := Subgroup.mem_sup_of_normal_left.mp hd
  have hkker : AlgEquiv.restrictNormalHom K hk = 1 := by
    have hker : hk ∈ (AlgEquiv.restrictNormalHom K).ker := by
      rwa [IntermediateField.restrictNormalHom_ker]
    exact MonoidHom.mem_ker.mp hker
  refine ⟨x₀ * hk, by rw [map_mul, hx₀, hkker, mul_one], ?_⟩
  have hker : y₀⁻¹ * (x₀ * hk) ∈ (AlgEquiv.restrictNormalHom L).ker := by
    rw [IntermediateField.restrictNormalHom_ker]
    have hcalc : y₀⁻¹ * (x₀ * hk) = hl⁻¹ := by
      have h1 : y₀⁻¹ * x₀ = (hk * hl)⁻¹ := by rw [hdecomp]; group
      calc y₀⁻¹ * (x₀ * hk) = (y₀⁻¹ * x₀) * hk := by group
        _ = (hk * hl)⁻¹ * hk := by rw [h1]
        _ = hl⁻¹ := by group
    rw [hcalc]
    exact inv_mem hhl
  rw [MonoidHom.mem_ker, map_mul, map_inv, hy₀] at hker
  exact (inv_mul_eq_one.mp hker).symm

variable [NumberField F] [NumberField E]

/-- Read-off along a normal subextension: if a prime of `𝓞 F` lies
in the Chebotarev fibre of `σ ∈ Gal(E / F)` and `σ` restricts to
`τ ∈ Gal(M / F)` for a normal intermediate field `M`, then `τ` is
exactly the arithmetic Frobenius at some unramified prime of
`𝓞 M` above it. Auxiliary for `BSD_CHEB_simultaneous_frobenius`. -/
private theorem frobenius_of_restrict {M : IntermediateField F E} [Normal F M]
    {σ : Gal(E/F)} {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (h𝔭 : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet F E (ConjClasses.mk σ))
    (τ : Gal(M/F)) (hτ : AlgEquiv.restrictNormalHom M σ = τ) :
    ∃ Q : Ideal (𝓞 M), Q.IsPrime ∧ Q.LiesOver 𝔭.asIdeal ∧
      Q.ramificationIdx (𝓞 F) = 1 ∧ IsArithFrobAt (𝓞 F) τ Q := by
  haveI : Algebra.IsSeparable F M :=
    Algebra.isSeparable_tower_bot_of_isSeparable F M E
  haveI : IsGalois F M := ⟨⟩
  have hM : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet F M (ConjClasses.mk τ) := by
    have hsub := NumberField.Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom
      (K := F) (L := E) (M := M) (C := ConjClasses.mk σ) h𝔭
    rwa [ConjClasses.map_mk, hτ] at hsub
  obtain ⟨Q, hQ⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hM
  have hprime : Q.1.IsPrime := Q.2.1
  have hlies : Q.1.LiesOver 𝔭.asIdeal := Q.2.2
  haveI : Q.1.IsPrime := hprime
  haveI : Q.1.LiesOver 𝔭.asIdeal := hlies
  have hun : Algebra.IsUnramifiedAt (𝓞 F) Q.1 :=
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hM Q.1
  refine ⟨Q.1, hprime, hlies, ?_, hQ⟩
  haveI : Algebra.IsUnramifiedAt (𝓞 F) Q.1 := hun
  exact Ideal.ramificationIdx_eq_one Q.1 (𝓞 F)

/-- **CHEB (R1)-b, simultaneous prescription.** With `E / F`,
`K`, `L`, `τK`, `τL` as in `BSD_CHEB_gluing`, there is a single
prime `𝔭` of `𝓞 F` at which both prescriptions are realized
exactly: `τK` is the arithmetic Frobenius at an unramified prime
of `𝓞 K` above `𝔭`, and `τL` is the arithmetic Frobenius at an
unramified prime of `𝓞 L` above the same `𝔭`. This is the
(R1-tower) simultaneous-prescription derivation of
`SCOPE-R1-RECORD-2026-12-31` §§1–2: glue the pair to one
automorphism of the ambient Galois field, produce its prime by
the vendored Chebotarev theorem, and read the two fibres back
down along restriction (`frobeniusPrimeSet_subset_map_restrictNormalHom`:
restriction takes no power). -/
theorem BSD_CHEB_simultaneous_frobenius (τK : Gal(K/F)) (τL : Gal(L/F))
    (h : ∀ x : ↥(K ⊓ L),
      (τK ⟨x.1, x.2.1⟩ : E) = (τL ⟨x.1, x.2.2⟩ : E)) :
    ∃ 𝔭 : Ideal (𝓞 F), 𝔭.IsPrime ∧
      (∃ QK : Ideal (𝓞 K), QK.IsPrime ∧ QK.LiesOver 𝔭 ∧
        QK.ramificationIdx (𝓞 F) = 1 ∧ IsArithFrobAt (𝓞 F) τK QK) ∧
      (∃ QL : Ideal (𝓞 L), QL.IsPrime ∧ QL.LiesOver 𝔭 ∧
        QL.ramificationIdx (𝓞 F) = 1 ∧ IsArithFrobAt (𝓞 F) τL QL) := by
  obtain ⟨σ, hσK, hσL⟩ := BSD_CHEB_gluing K L τK τL h
  obtain ⟨𝔭, h𝔭⟩ := (NumberField.Chebotarev.infinite_frobeniusPrimeSet F E
    (ConjClasses.mk σ)).nonempty
  exact ⟨𝔭.asIdeal, 𝔭.isPrime,
    frobenius_of_restrict h𝔭 τK hσK, frobenius_of_restrict h𝔭 τL hσL⟩

end Gluing

end Towers.BSD
