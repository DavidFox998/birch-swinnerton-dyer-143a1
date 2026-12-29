/-
BSD_HMW_Hermite_H2 — hMW programme (BSD Kolyvagin grounding, build-head tree,
pin Lean/Mathlib v4.12.0), Hermite stage, fire H2: the relative discriminant
tower formula, proved in-house at the pin.

PROVENANCE / SCOPE. The governing scoping (HERMITE-SCOPING-2026-12-11.md)
names the pin's absence: Mathlib at v4.12.0 has NO relative discriminant and
NO discriminant tower formula (RingTheory/Discriminant.lean at the pin has
basis-change and embeddings formulas only; there is no different-ideal API).
This module builds the tower formula at the level of bases, over a
characteristic-zero base field F (the programme's consumption is F = ℚ):

  discr_F(product basis of b, c) = (discr_F b) ^ [L:K] · N_{K/F}(discr_K c)

for a tower F ⊆ K ⊆ L of finite separable field extensions, b a basis of K/F
and c a basis of L/K, the product basis being `Basis.smulTower`. The proof is
the classical embeddings-matrix factorisation: in an algebraic closure E the
embeddings matrix of the product basis factors as a Kronecker product times a
block-diagonal matrix whose blocks are the embeddings matrices of c over the
individual embeddings of K; determinants and the norm-as-product-of-embeddings
formula finish it. The number-field corollary `BSD_H2_discr_tower_numberField`
restates the formula with `(NumberField.discr K : ℚ)` for the base.

This fire is the tower formula ONLY. The ramification support/exponent bound
on the relative discriminant (the remaining input to the H3 assembly) is NOT
in this module: it needs the different-ideal theory the pin lacks, and it is
not claimed here.

PORT NOTE (Route 1 S2, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs (all pin renames; same declarations): (1) `Basis` →
`Module.Basis` in all binder types and `Basis.smulTower_apply` →
`Module.Basis.smulTower_apply` (Basis moved into the Module
namespace at this pin); (2) `finrank_eq_card_basis` →
`Module.finrank_eq_card_basis` (6 occurrences) and `finrank` →
`Module.finrank` in the number-field corollary. No other change.
Original header above carried verbatim.
-/

import Mathlib
import Towers.BSD.BSD_HMW_Hermite_H1

open FiniteDimensional Matrix

noncomputable section

variable {F K L E : Type*} [Field F] [Field K] [Field L] [Field E]
  [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
  [Algebra F E] [IsAlgClosed E] [CharZero F]
  [FiniteDimensional F K] [FiniteDimensional K L]
  [Algebra.IsSeparable F K] [Algebra.IsSeparable K L]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The `F`-embeddings of `K` into the algebraically closed field `E`,
indexed by `ι`, chosen from the cardinality computation
`AlgHom.card`. -/
def BSD_H2_embK (b : Module.Basis ι F K) : ι ≃ (K →ₐ[F] E) :=
  Fintype.equivOfCardEq ((Module.finrank_eq_card_basis b).symm.trans (AlgHom.card F K E).symm)

/-- The fibre identification: for an `F`-embedding `σ` of `K` into `E`, the
`K`-embeddings of `L` into `E` — where `E` carries the `K`-algebra structure
given by `σ` — are exactly the `F`-embeddings of `L` into `E` whose
restriction to `K` is `σ`. -/
def BSD_H2_fiberEquiv (σ : K →ₐ[F] E) :
    letI : Algebra K E := σ.toRingHom.toAlgebra
    (L →ₐ[K] E) ≃ {ψ : L →ₐ[F] E // ψ.comp (IsScalarTower.toAlgHom F K L) = σ} :=
  letI : Algebra K E := σ.toRingHom.toAlgebra
  { toFun := fun φ => ⟨φ.restrictScalars F, by
      apply AlgHom.ext
      intro x
      show φ (algebraMap K L x) = σ x
      rw [AlgHom.commutes φ x]
      rfl⟩,
    invFun := fun ψ =>
      { toRingHom := ψ.1.toRingHom,
        commutes' := by
          intro x
          show ψ.1 (algebraMap K L x) = algebraMap K E x
          have h := AlgHom.congr_fun ψ.2 x
          simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at h
          rw [h]
          rfl },
    left_inv := fun φ => by
      apply AlgHom.ext
      intro x
      rfl,
    right_inv := fun ψ => by
      apply Subtype.ext
      apply AlgHom.ext
      intro x
      rfl }

/-- The `K`-embeddings of `L` into `E` lying over `σ`, indexed by `κ`,
transported along the fibre identification to `F`-embeddings of `L`. -/
def BSD_H2_fiberEmb (σ : K →ₐ[F] E) (c : Module.Basis κ K L) :
    κ ≃ {ψ : L →ₐ[F] E // ψ.comp (IsScalarTower.toAlgHom F K L) = σ} :=
  letI : Algebra K E := σ.toRingHom.toAlgebra
  (Fintype.equivOfCardEq ((Module.finrank_eq_card_basis c).symm.trans (AlgHom.card K L E).symm)).trans
    (BSD_H2_fiberEquiv σ)

/-- The block of the tower embeddings matrix lying over `σ`: the embeddings
matrix of the basis `c` of `L/K` into `E` with the `K`-algebra structure
given by `σ`. -/
def BSD_H2_block (σ : K →ₐ[F] E) (c : Module.Basis κ K L) : Matrix κ κ E :=
  fun j j' => (BSD_H2_fiberEmb σ c j').1 (c j)

/-- The `F`-embeddings of `L` into `E`, indexed by `ι × κ`, assembled from
the embeddings of `K` and the fibre embeddings of `L`. -/
def BSD_H2_embL (b : Module.Basis ι F K) (c : Module.Basis κ K L) : (ι × κ) ≃ (L →ₐ[F] E) :=
  (Equiv.sigmaEquivProd ι κ).symm.trans
    ((Equiv.sigmaCongrLeft (BSD_H2_embK b) (β := fun _ => κ)).trans
      ((Equiv.sigmaCongrRight (fun σ => BSD_H2_fiberEmb σ c)).trans
        (Equiv.sigmaFiberEquiv
          (fun ψ : L →ₐ[F] E => ψ.comp (IsScalarTower.toAlgHom F K L)))))

omit [CharZero F] [FiniteDimensional F K] [Algebra.IsSeparable F K] [DecidableEq κ] in
theorem BSD_H2_block_apply (σ : K →ₐ[F] E) (c : Module.Basis κ K L) (j j' : κ) :
    BSD_H2_block σ c j j' = (BSD_H2_fiberEmb σ c j').1 (c j) :=
  rfl

omit [CharZero F] [DecidableEq ι] [DecidableEq κ] in
theorem BSD_H2_embL_apply (b : Module.Basis ι F K) (c : Module.Basis κ K L) (i' : ι) (j' : κ) (y : L) :
    BSD_H2_embL (E := E) b c (i', j') y
      = (BSD_H2_fiberEmb (E := E) (BSD_H2_embK (E := E) b i') c j').1 y := by
  rfl

/-- **The relative discriminant tower formula.** For a tower `F ⊆ K ⊆ L` of
finite separable field extensions over a characteristic-zero base, with `b`
a basis of `K/F` and `c` a basis of `L/K`, the discriminant of the product
basis factors through the two relative discriminants:
`discr_F(b · c) = (discr_F b)^[L:K] · N_{K/F}(discr_K c)`. -/
theorem BSD_H2_discr_tower {E : Type*} [Field E] [Algebra F E] [IsAlgClosed E]
    (b : Module.Basis ι F K) (c : Module.Basis κ K L) :
    Algebra.discr F (⇑(b.smulTower c)) =
      (Algebra.discr F (⇑b)) ^ Fintype.card κ * Algebra.norm F (Algebra.discr K (⇑c)) := by
  classical
  haveI : Module.Finite F L := Module.Finite.trans K L
  haveI : FiniteDimensional F L := Module.Finite.trans K L
  haveI : Algebra.IsSeparable F L := inferInstance
  set A : Matrix ι ι E := Algebra.embeddingsMatrixReindex F E (⇑b) (BSD_H2_embK b) with hA
  set C : (K →ₐ[F] E) → Matrix κ κ E := fun σ => BSD_H2_block σ c with hC
  set D : Matrix (ι × κ) (ι × κ) E :=
    (Matrix.blockDiagonal C).submatrix
      (⇑((Equiv.prodComm ι κ).trans (Equiv.prodCongr (Equiv.refl κ) (BSD_H2_embK b))))
      (⇑((Equiv.prodComm ι κ).trans (Equiv.prodCongr (Equiv.refl κ) (BSD_H2_embK b)))) with hD
  set N : Matrix (ι × κ) (ι × κ) E :=
    Algebra.embeddingsMatrixReindex F E (⇑(b.smulTower c)) (BSD_H2_embL b c) with hN
  have hAentry : ∀ i i', A i i' = (BSD_H2_embK b i') (b i) := by
    intro i i'
    simp [hA, Algebra.embeddingsMatrixReindex, Matrix.reindex_apply,
      Algebra.embeddingsMatrix_apply]
  have hNentry : ∀ i j i' j', N (i, j) (i', j') =
      A i i' * C (BSD_H2_embK b i') j j' := by
    intro i j i' j'
    have e1 : N (i, j) (i', j') = (BSD_H2_embL b c (i', j')) ((b.smulTower c) (i, j)) := by
      simp [hN, Algebra.embeddingsMatrixReindex, Matrix.reindex_apply,
        Algebra.embeddingsMatrix_apply]
    rw [e1, BSD_H2_embL_apply, Module.Basis.smulTower_apply, Algebra.smul_def, _root_.map_mul]
    have e2 : (BSD_H2_fiberEmb (E := E) (BSD_H2_embK (E := E) b i') c j').1
        (algebraMap K L (b i))
        = (BSD_H2_embK (E := E) b i') (b i) := by
      have h := (BSD_H2_fiberEmb (E := E) (BSD_H2_embK (E := E) b i') c j').2
      have h' := AlgHom.congr_fun h (b i)
      simpa [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] using h'
    rw [e2, ← hAentry, show (BSD_H2_fiberEmb (E := E) (BSD_H2_embK (E := E) b i') c j').1 (c j)
      = C (BSD_H2_embK b i') j j' from (BSD_H2_block_apply _ _ _ _).symm]
  have hDentry : ∀ i j i' j', D (i, j) (i', j') =
      if (BSD_H2_embK (E := E) b i) = (BSD_H2_embK (E := E) b i') then
        C (BSD_H2_embK b i) j j' else 0 := by
    intro i j i' j'
    simp [hD, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodComm_apply,
      Equiv.prodCongr_apply, Equiv.refl_apply, Matrix.blockDiagonal_apply]
  have hfactor : N = Matrix.kroneckerMap (· * ·) A 1 * D := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    rw [hNentry, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hinner : ∀ r₁ : ι, (∑ r₂ : κ,
        (A i r₁ * (if j = r₂ then (1 : E) else 0)) * D (r₁, r₂) (i', j'))
        = A i r₁ * D (r₁, j) (i', j') := by
      intro r₁
      have hterm : ∀ r₂ : κ, (A i r₁ * (if j = r₂ then (1 : E) else 0)) * D (r₁, r₂) (i', j')
          = if j = r₂ then A i r₁ * D (r₁, r₂) (i', j') else 0 := by
        intro r₂
        by_cases h : j = r₂
        · rw [if_pos h, if_pos h, mul_one]
        · rw [if_neg h, if_neg h, mul_zero, zero_mul]
      rw [Finset.sum_congr rfl (fun r₂ _ => hterm r₂), Finset.sum_ite_eq,
        if_pos (Finset.mem_univ j)]
    rw [Finset.sum_congr rfl (fun r₁ _ => hinner r₁)]
    have houter : (∑ r₁ : ι, A i r₁ * D (r₁, j) (i', j'))
        = ∑ r₁ : ι, if i' = r₁ then A i r₁ * C (BSD_H2_embK b i') j j' else 0 := by
      apply Finset.sum_congr rfl
      intro r₁ _
      rw [hDentry]
      by_cases h : r₁ = i'
      · subst h; simp
      · have hne : (BSD_H2_embK (E := E) b r₁) ≠ (BSD_H2_embK (E := E) b i') :=
          fun hh => h ((BSD_H2_embK (E := E) b).injective hh)
        rw [if_neg hne, if_neg (fun hh : i' = r₁ => h hh.symm), mul_zero]
    rw [houter, Finset.sum_ite_eq, if_pos (Finset.mem_univ i')]
  have hdetN : (algebraMap F E) (Algebra.discr F (⇑(b.smulTower c))) = N.det ^ 2 :=
    Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F E _ (BSD_H2_embL b c)
  have hdetA : (algebraMap F E) (Algebra.discr F (⇑b)) = A.det ^ 2 :=
    Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F E _ (BSD_H2_embK b)
  have hdetC : ∀ σ : K →ₐ[F] E, (C σ).det ^ 2 = σ (Algebra.discr K (⇑c)) := by
    intro σ
    letI : Algebra K E := σ.toRingHom.toAlgebra
    have hid : C σ = Algebra.embeddingsMatrixReindex K E (⇑c)
        (Fintype.equivOfCardEq ((Module.finrank_eq_card_basis c).symm.trans
          (AlgHom.card K L E).symm)) := by
      ext j j'
      show (BSD_H2_fiberEmb σ c j').1 (c j) = _
      have hval : (BSD_H2_fiberEmb σ c j').1 =
          ((Fintype.equivOfCardEq ((Module.finrank_eq_card_basis c).symm.trans
            (AlgHom.card K L E).symm) : κ ≃ (L →ₐ[K] E)) j').restrictScalars F := rfl
      rw [hval]
      simp [Algebra.embeddingsMatrixReindex, Matrix.reindex_apply,
        Algebra.embeddingsMatrix_apply]
    rw [hid]
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K E (⇑c)
      (Fintype.equivOfCardEq ((Module.finrank_eq_card_basis c).symm.trans (AlgHom.card K L E).symm))
    have hmap : algebraMap K E (Algebra.discr K (⇑c)) = σ (Algebra.discr K (⇑c)) := rfl
    rw [hmap] at h
    exact h.symm
  have hdetD : D.det = ∏ σ : K →ₐ[F] E, (C σ).det := by
    have h1 : D.det = (Matrix.blockDiagonal C).det :=
      Matrix.det_submatrix_equiv_self _ _
    rw [h1, Matrix.det_blockDiagonal]
  have hdetkron : (Matrix.kroneckerMap (· * ·) A (1 : Matrix κ κ E)).det
      = A.det ^ Fintype.card κ := by
    rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]
  have hfinal : (algebraMap F E) (Algebra.discr F (⇑(b.smulTower c))) =
      (algebraMap F E) ((Algebra.discr F (⇑b)) ^ Fintype.card κ
        * Algebra.norm F (Algebra.discr K (⇑c))) := by
    have hpow : (A.det ^ Fintype.card κ) ^ 2 = (A.det ^ 2) ^ Fintype.card κ := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [hdetN, hfactor, Matrix.det_mul, hdetkron, hdetD, mul_pow, hpow,
      ← hdetA, ← map_pow]
    have hprod : (∏ σ : K →ₐ[F] E, (C σ).det) ^ 2
        = ∏ σ : K →ₐ[F] E, ((C σ).det ^ 2) := by
      rw [pow_two, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun σ _ => (pow_two _).symm)
    rw [hprod, Finset.prod_congr rfl (fun σ _ => hdetC σ),
      ← Algebra.norm_eq_prod_embeddings F E (Algebra.discr K (⇑c)), ← _root_.map_mul]
  exact (algebraMap F E).injective hfinal

end

/-- The tower formula over `ℚ` in number-field dress: for number fields
`ℚ ⊆ K ⊆ L` and any basis `c` of `L/K`, the `ℚ`-discriminant of the product
of the integral basis of `K` with `c` factors as
`(discr K)^[L:K] · N_{K/ℚ}(discr_K c)`. -/
theorem BSD_H2_discr_tower_numberField {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L]
    [IsScalarTower ℚ K L] [FiniteDimensional K L]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Module.Basis κ K L) :
    Algebra.discr ℚ (⇑((NumberField.integralBasis K).smulTower c)) =
      (NumberField.discr K : ℚ) ^ Module.finrank K L
        * Algebra.norm ℚ (Algebra.discr K (⇑c)) := by
  classical
  have h := BSD_H2_discr_tower (F := ℚ) (K := K) (L := L) (E := AlgebraicClosure ℚ)
    (NumberField.integralBasis K) c
  rw [← NumberField.coe_discr K, ← Module.finrank_eq_card_basis c] at h
  exact h
