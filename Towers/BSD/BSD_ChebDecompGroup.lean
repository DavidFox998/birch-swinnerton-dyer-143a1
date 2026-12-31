/-
CHEB-0 — the decomposition group, packaged for the crossing (ℚ-side bricks,
CHEB programme; pricing: SCOPE-CHEBOTAREV-RECORD-2026-12-31 §3, CHEB-0 band
150–350).

§A. `BSD_Cheb_decompGroup 𝔓` := `MulAction.stabilizer Gal(N/K) 𝔓` for a prime
`𝔓` of `𝓞 N`, `N/K` finite Galois of number fields — the decomposition group
in the form the K43 crossing consumes (cf. the model's `BSD_decompGroup`,
identified with this shape at finite level by `BSD_Cheb_decompGroup_model` in
`BSD_ChebModelIdent`).

§B. Finite-level transport along `AlgEquiv.restrictNormalHom`: the image of
the decomposition group at `𝔓` is the decomposition group at the contraction
of `𝔓` to an intermediate Galois field `M`, along the hand-built ring map
`BSD_Cheb_roiMap : 𝓞 ↥M →+* 𝓞 N` (the contraction needs an actual ring hom;
Mathlib has no `Algebra (𝓞 ↥M) (𝓞 N)`).

The action of `Gal(N/K)` on `𝓞 N` is Mathlib's subtype action
(NumberField/Basic.lean: the `MulSemiringAction G (𝓞 K)` instance via
`integralClosure`) — the same instance the cyclotomic Frobenius theorem
(`IsCyclotomicExtension.Rat.galEquivZMod_stabilizer`) is stated in.
-/

import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.NumberField.Basic

open NumberField
open scoped Pointwise

namespace Towers.BSD

variable (K N : Type*) [Field K] [Field N] [NumberField K] [NumberField N]
  [Algebra K N] [FiniteDimensional K N] [IsGalois K N]

/-- §A. The decomposition group of a prime `𝔓` of `𝓞 N` in `Gal(N/K)`. -/
def BSD_Cheb_decompGroup (𝔓 : Ideal (𝓞 N)) : Subgroup Gal(N/K) :=
  MulAction.stabilizer Gal(N/K) 𝔓

theorem BSD_Cheb_mem_decompGroup {𝔓 : Ideal (𝓞 N)} {σ : Gal(N/K)} :
    σ ∈ BSD_Cheb_decompGroup K N 𝔓 ↔ σ • 𝔓 = 𝔓 :=
  MulAction.mem_stabilizer_iff

/-- The ring hom `𝓞 ↥M →+* 𝓞 N` along an intermediate field, used to contract
primes. Hand-built: Mathlib has no `Algebra (𝓞 ↥M) (𝓞 N)`. Built by
restricting the scalar-tower AlgHom to the integral closures. -/
noncomputable def BSD_Cheb_roiMap (M : IntermediateField K N) :
    𝓞 ↥M →+* 𝓞 N :=
  (((IsScalarTower.toAlgHom K ↥M N).restrictScalars ℤ).restrict
    (integralClosure ℤ ↥M) (integralClosure ℤ N)
    (fun x hx => (mem_integralClosure_iff ℤ N).mpr
      (IsIntegral.map ((IsScalarTower.toAlgHom K ↥M N).restrictScalars ℤ)
        ((mem_integralClosure_iff ℤ ↥M).mp hx))))

theorem BSD_Cheb_roiMap_apply_coe (M : IntermediateField K N) (x : 𝓞 ↥M) :
    ((BSD_Cheb_roiMap K N M x : 𝓞 N) : N) = algebraMap ↥M N (x : ↥M) :=
  rfl

/-- The intertwining identity for `BSD_Cheb_roiMap`: it commutes the
`Gal(↥M/K)`-action on `𝓞 ↥M` with the `Gal(N/K)`-action on `𝓞 N` along
`AlgEquiv.restrictNormalHom`. -/
theorem BSD_Cheb_roiMap_smul (M : IntermediateField K N) [IsGalois K ↥M]
    (g : Gal(N/K)) (x : 𝓞 ↥M) :
    BSD_Cheb_roiMap K N M ((AlgEquiv.restrictNormalHom ↥M g) • x) =
      g • BSD_Cheb_roiMap K N M x := by
  apply Subtype.ext
  show algebraMap ↥M N (((AlgEquiv.restrictNormalHom ↥M g) • x : 𝓞 ↥M) : ↥M) =
    g (algebraMap ↥M N (x : ↥M))
  rw [show (((AlgEquiv.restrictNormalHom ↥M g) • x : 𝓞 ↥M) : ↥M) =
      (AlgEquiv.restrictNormalHom ↥M g) ((x : 𝓞 ↥M) : ↥M) from rfl]
  show (algebraMap ↥M N) ((g.restrictNormal ↥M) ((x : 𝓞 ↥M) : ↥M)) =
    g ((algebraMap ↥M N) ((x : 𝓞 ↥M) : ↥M))
  rw [AlgEquiv.restrictNormal_commutes]

/-- §B. Finite-level transport of the decomposition group: restricting
`Gal(N/K)` to an intermediate Galois field `M`, the decomposition group at
`𝔓` maps onto the decomposition group at the contraction of `𝔓` to `𝓞 ↥M`. -/
theorem BSD_Cheb_decompGroup_map_restrictNormal (M : IntermediateField K N)
    [IsGalois K ↥M] (𝔓 : Ideal (𝓞 N)) [𝔓.IsPrime] :
    (BSD_Cheb_decompGroup K N 𝔓).map (AlgEquiv.restrictNormalHom ↥M) =
      MulAction.stabilizer Gal(↥M/K) (𝔓.comap (BSD_Cheb_roiMap K N M)) := by
  letI : Algebra (𝓞 ↥M) (𝓞 N) := (BSD_Cheb_roiMap K N M).toAlgebra
  haveI : 𝔓.LiesOver (𝔓.comap (BSD_Cheb_roiMap K N M)) := ⟨by
    ext y
    rw [Ideal.mem_under, Ideal.mem_comap, RingHom.algebraMap_toAlgebra]⟩
  haveI : Algebra.IsInvariant (𝓞 ↥M) (𝓞 N) ↥M.fixingSubgroup := by
    refine ⟨fun x hx => ?_⟩
    have hfix : ∀ g ∈ M.fixingSubgroup, g (x : N) = (x : N) := by
      intro g hg
      have h := hx ⟨g, hg⟩
      have hcoe : (((⟨g, hg⟩ : ↥M.fixingSubgroup) • x : 𝓞 N) : N) = g (x : N) :=
        rfl
      rw [h] at hcoe
      exact hcoe.symm
    have hxM : (x : N) ∈ M := by
      have h1 : (x : N) ∈ IntermediateField.fixedField M.fixingSubgroup :=
        (IntermediateField.mem_fixedField_iff _ _).mpr hfix
      rwa [IsGalois.fixedField_fixingSubgroup] at h1
    have hxint : IsIntegral ℤ (x : N) := (mem_integralClosure_iff ℤ N).mp x.2
    have hint0 : IsIntegral ℤ
        (((IsScalarTower.toAlgHom K ↥M N).restrictScalars ℤ)
          (⟨(x : N), hxM⟩ : ↥M)) := by
      show IsIntegral ℤ (algebraMap ↥M N (⟨(x : N), hxM⟩ : ↥M))
      exact hxint
    have hint : IsIntegral ℤ (⟨(x : N), hxM⟩ : ↥M) :=
      (isIntegral_algHom_iff ((IsScalarTower.toAlgHom K ↥M N).restrictScalars ℤ)
        (FaithfulSMul.algebraMap_injective ↥M N) (x := ⟨(x : N), hxM⟩)).mp hint0
    refine ⟨⟨⟨(x : N), hxM⟩, (mem_integralClosure_iff ℤ ↥M).mpr hint⟩, ?_⟩
    rw [RingHom.algebraMap_toAlgebra]
    apply Subtype.ext
    exact BSD_Cheb_roiMap_apply_coe K N M _
  exact Ideal.map_stabilizer_of_surjective (AlgEquiv.restrictNormalHom ↥M)
    M.fixingSubgroup (𝔓.comap (BSD_Cheb_roiMap K N M)) 𝔓
    (AlgEquiv.restrictNormalHom_surjective N)
    (IntermediateField.restrictNormalHom_ker M).ge
    (fun g x => by
      rw [RingHom.algebraMap_toAlgebra]
      exact BSD_Cheb_roiMap_smul K N M g x)

/-- §C, step 1: at an unramified prime (ramification index `1`) the inertia
group is trivial. -/
theorem BSD_Cheb_inertia_eq_bot_of_ramificationIdx_eq_one
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (𝔓 : Ideal (𝓞 N)) [𝔓.IsPrime] [𝔓.LiesOver 𝔭]
    (h𝔓 : 𝔓.ramificationIdx (𝓞 K) = 1) :
    𝔓.inertia Gal(N/K) = ⊥ := by
  have hcard := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(N/K)) 𝔭 𝔓
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭 𝔓 Gal(N/K), h𝔓] at hcard
  exact Subgroup.eq_bot_of_card_eq _ hcard

/-- §C, step 2: the inertia group of the decomposition group, as a subgroup
of `Gal(N/K)`, is the inertia group of the whole group cut to the
decomposition group. -/
theorem BSD_Cheb_inertia_stabilizer (𝔓 : Ideal (𝓞 N)) :
    𝔓.inertia (↥(MulAction.stabilizer Gal(N/K) 𝔓)) =
      (𝔓.inertia Gal(N/K)).subgroupOf (MulAction.stabilizer Gal(N/K) 𝔓) := by
  ext σ
  rw [Subgroup.mem_subgroupOf, Ideal.mem_inertia, Ideal.mem_inertia]
  exact forall_congr' fun x => Iff.rfl

/-- §C. Frobenius generation of the decomposition group at an unramified
prime: for `𝔓` above `𝔭 ≠ ⊥` with ramification index `1`, there is
`φ ∈ D(𝔓)` with `D(𝔓) = ⟨φ⟩` (as a subgroup of `Gal(N/K)`) acting on
residues as the Frobenius: `φ • x ≡ x ^ #(𝓞 K ⧸ 𝔭) (mod 𝔓)` for all
`x : 𝓞 N`. (The pointwise form is the statement: `Ideal.Quotient.field`
is a def, not an instance, so the residue-field Galois group cannot be
named in a theorem statement at the pin; inside the proof `φ` is built as
the preimage of `FiniteField.frobeniusAlgEquivOfAlgebraic` under
`Ideal.Quotient.stabilizerHom`.) -/
theorem BSD_Cheb_decompGroup_eq_zpowers_frobenius
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥)
    (𝔓 : Ideal (𝓞 N)) [𝔓.IsPrime] [𝔓.LiesOver 𝔭]
    (h𝔓 : 𝔓.ramificationIdx (𝓞 K) = 1) :
    ∃ φ : MulAction.stabilizer Gal(N/K) 𝔓,
      BSD_Cheb_decompGroup K N 𝔓 = Subgroup.zpowers (φ : Gal(N/K)) ∧
      ∀ x : 𝓞 N, Ideal.Quotient.mk 𝔓 (φ • x) =
        (Ideal.Quotient.mk 𝔓 x) ^ (Nat.card (𝓞 K ⧸ 𝔭)) := by
  haveI : NeZero 𝔭 := ⟨h𝔭⟩
  have h𝔓ne : 𝔓 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h𝔭 𝔓
  haveI : NeZero 𝔓 := ⟨h𝔓ne⟩
  haveI : Fintype (𝓞 K ⧸ 𝔭) := Fintype.ofFinite _
  haveI : 𝔭.IsMaximal := (inferInstance : Ideal.IsPrime 𝔭).isMaximal h𝔭
  haveI : 𝔓.IsMaximal := (inferInstance : Ideal.IsPrime 𝔓).isMaximal h𝔓ne
  letI : Field (𝓞 K ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  letI : Field (𝓞 N ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  have hI : 𝔓.inertia Gal(N/K) = ⊥ :=
    BSD_Cheb_inertia_eq_bot_of_ramificationIdx_eq_one K N 𝔭 𝔓 h𝔓
  have hker : (Ideal.Quotient.stabilizerHom 𝔓 𝔭 Gal(N/K)).ker = ⊥ := by
    rw [Ideal.Quotient.ker_stabilizerHom, BSD_Cheb_inertia_stabilizer K N 𝔓, hI]
    ext σ
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_bot]
    show (σ : Gal(N/K)) = ((1 : MulAction.stabilizer Gal(N/K) 𝔓) : Gal(N/K)) ↔
      σ = 1
    exact Subtype.ext_iff.symm
  have hbij : Function.Bijective (Ideal.Quotient.stabilizerHom 𝔓 𝔭 Gal(N/K)) :=
    ⟨(MonoidHom.ker_eq_bot_iff _).mp hker,
      Ideal.Quotient.stabilizerHom_surjective Gal(N/K) 𝔭 𝔓⟩
  set E : MulAction.stabilizer Gal(N/K) 𝔓 ≃* Gal((𝓞 N ⧸ 𝔓)/(𝓞 K ⧸ 𝔭)) :=
    MulEquiv.ofBijective (Ideal.Quotient.stabilizerHom 𝔓 𝔭 Gal(N/K)) hbij
    with hEdef
  set ψ : Gal((𝓞 N ⧸ 𝔓)/(𝓞 K ⧸ 𝔭)) :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ 𝔭) (𝓞 N ⧸ 𝔓) with hψdef
  have hstab : Ideal.Quotient.stabilizerHom 𝔓 𝔭 Gal(N/K) (E.symm ψ) = ψ := by
    have h1 : E (E.symm ψ) = ψ := MulEquiv.apply_symm_apply E ψ
    have h2 : E (E.symm ψ) =
        Ideal.Quotient.stabilizerHom 𝔓 𝔭 Gal(N/K) (E.symm ψ) := rfl
    rw [h2] at h1
    exact h1
  refine ⟨E.symm ψ, ?_, ?_⟩
  · have hgen : Subgroup.zpowers ψ = ⊤ := by
      rw [Subgroup.eq_top_iff']
      intro y
      rw [Subgroup.mem_zpowers_iff]
      obtain ⟨n, hn⟩ :=
        (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
          (𝓞 K ⧸ 𝔭) (𝓞 N ⧸ 𝔓)).2 y
      exact ⟨(n : ℕ), by rw [zpow_natCast]; exact hn⟩
    have hφ : Subgroup.zpowers (E.symm ψ) = ⊤ := by
      have hmap : (Subgroup.zpowers (E.symm ψ)).map E.toMonoidHom =
          Subgroup.zpowers ψ := by
        ext y
        constructor
        · intro hy
          obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hy
          obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hh
          refine Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩
          rw [← hn, map_zpow, MulEquiv.coe_toMonoidHom,
            MulEquiv.apply_symm_apply]
        · intro hy
          obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hy
          refine Subgroup.mem_map.mpr
            ⟨(E.symm ψ) ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩, ?_⟩
          rw [map_zpow, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
            hn]
      rw [hgen] at hmap
      rw [Subgroup.eq_top_iff']
      intro d
      have hd : E d ∈ (Subgroup.zpowers (E.symm ψ)).map E.toMonoidHom := by
        rw [hmap]
        trivial
      obtain ⟨h, hh, hhd⟩ := Subgroup.mem_map.mp hd
      have hdd : h = d := E.injective hhd
      rwa [hdd] at hh
    have hmap2 : (Subgroup.zpowers (E.symm ψ)).map
        (MulAction.stabilizer Gal(N/K) 𝔓).subtype =
        Subgroup.zpowers ((E.symm ψ : MulAction.stabilizer Gal(N/K) 𝔓) :
          Gal(N/K)) := by
      ext y
      constructor
      · intro hy
        obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hy
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hh
        refine Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩
        rw [← hn, Subgroup.subtype_apply]
        exact (Subgroup.coe_zpow _ _ _).symm
      · intro hy
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hy
        refine Subgroup.mem_map.mpr
          ⟨(E.symm ψ) ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩, ?_⟩
        rw [Subgroup.subtype_apply, Subgroup.coe_zpow, hn]
    rw [hφ, Subgroup.map_top, Subgroup.range_subtype] at hmap2
    exact hmap2
  · intro x
    have h2 : Ideal.Quotient.stabilizerHom 𝔓 𝔭 Gal(N/K) (E.symm ψ)
        (Ideal.Quotient.mk 𝔓 x) =
        (Ideal.Quotient.mk 𝔓 x) ^ (Nat.card (𝓞 K ⧸ 𝔭)) := by
      rw [hstab]
      show ψ (Ideal.Quotient.mk 𝔓 x) = _
      rw [hψdef, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
        Nat.card_eq_fintype_card]
    rwa [Ideal.Quotient.stabilizerHom_apply] at h2

end Towers.BSD
