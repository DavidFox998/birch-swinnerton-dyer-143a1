/-
VAN Lane A, brick A1-1 — χ-detection data (statement banked in
`k12-grounding/k14/van/VAN-PROGRAMME-RECORD-2026-12-31.md`,
Lane A BUILD A1 section, before building; §A4 scoping).

`χ_ξ` does not factor through any `Gal(M/K43)`. It factors
through the image of `D₂` in the normalizer quotient
`N(H_ξ)/H_ξ`, where `H_ξ` is the image of `ker χ_ξ` in
`BSD_GK`. This brick builds that data: `H_ξ` of finite
index, `L_ξ = fixedField H_ξ` finite-dimensional (via a
general finrank bound for fixed fields of finite-index
subgroups), `D₂ ≤ N(H_ξ)`, and the factored character
`χ̄` with `χ_ξ(d) = χ̄(d mod H_ξ)`.

Normalizer note (§A3 census): Mathlib's normalizer at the
pin is the SET normalizer (`Subgroup.normalizer (S : Set G)`);
there is no subgroup-argument normalizer API in
`Towers/BSD`. The work below is raw subgroup algebra.
-/

import Towers.BSD.BSD_VAN_ResHC
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.LinearAlgebra.Dimension.Finite

namespace Towers.BSD

open IntermediateField

/-- **A1-1.** `H_ξ`: the image of `ker χ_ξ` in `BSD_GK`. -/
noncomputable def BSD_Hxi (ξ : BSD_H1_E2) : Subgroup BSD_GK :=
  (MonoidHom.ker (BSD_chi ξ)).map BSD_D2.subtype

theorem BSD_Hxi_le_D2 (ξ : BSD_H1_E2) : BSD_Hxi ξ ≤ BSD_D2 :=
  Subgroup.map_subtype_le _

theorem BSD_mem_Hxi {ξ : BSD_H1_E2} {g : BSD_GK} :
    g ∈ BSD_Hxi ξ ↔
      ∃ hg : g ∈ BSD_D2, (⟨g, hg⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ) := by
  constructor
  · intro h
    rw [BSD_Hxi, Subgroup.mem_map] at h
    obtain ⟨d, hd, rfl⟩ := h
    exact ⟨d.2, hd⟩
  · rintro ⟨hg, h⟩
    rw [BSD_Hxi, Subgroup.mem_map]
    exact ⟨⟨g, hg⟩, h, rfl⟩

theorem BSD_mem_Hxi_of_mem_ker {ξ : BSD_H1_E2} {g : BSD_GK} (hg : g ∈ BSD_D2)
    (h : (⟨g, hg⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ)) : g ∈ BSD_Hxi ξ :=
  BSD_mem_Hxi.mpr ⟨hg, h⟩

/-- **A1-1.** `H_ξ` has finite index in `BSD_GK`:
`ker χ_ξ` has finite index in `D₂` (`BSD_K3_4a_chi_closed`)
and `D₂` has finite index in `BSD_GK` (`BSD_D2_finiteIndex`);
indices multiply along `Subgroup.index_map_subtype`. -/
theorem BSD_Hxi_finiteIndex (ξ : BSD_H1_E2) : (BSD_Hxi ξ).FiniteIndex := by
  haveI := (BSD_K3_4a_chi_closed ξ).1
  haveI := BSD_D2_finiteIndex
  have h : (BSD_Hxi ξ).index =
      (MonoidHom.ker (BSD_chi ξ)).index * BSD_D2.index :=
    Subgroup.index_map_subtype _
  exact ⟨by
    rw [h]
    exact Nat.mul_ne_zero (MonoidHom.ker (BSD_chi ξ)).index_ne_zero
      BSD_D2.index_ne_zero⟩

/-- **A1-1, the finrank bound.** A finite adjoin inside the
fixed field of a finite-index subgroup `H` has finrank at
most `H.index`. Proof: pass to the normal closure `N` of
the adjoin (finite Galois), where the adjoin lies in the
fixed field of `H.map (BSD_restrictHom N)`; the finite
correspondence computes that fixed field's finrank as the
index of the image, which divides `H.index`. -/
theorem BSD_finrank_adjoin_le_index {H : Subgroup BSD_GK} [H.FiniteIndex]
    {s : Finset BSD_Kbar43}
    (hs : ∀ x ∈ s, x ∈ IntermediateField.fixedField H) :
    Module.finrank BSD_K43
        (IntermediateField.adjoin BSD_K43 (s : Set BSD_Kbar43)) ≤ H.index := by
  classical
  have hAle : IntermediateField.adjoin BSD_K43 (s : Set BSD_Kbar43) ≤
      IntermediateField.fixedField H :=
    IntermediateField.adjoin_le_iff.mpr (fun x hx => hs x (Finset.mem_coe.mp hx))
  have hAfin : FiniteDimensional BSD_K43
      (IntermediateField.adjoin BSD_K43 (s : Set BSD_Kbar43)) :=
    IntermediateField.finiteDimensional_adjoin
      (fun x _ => Algebra.IsIntegral.isIntegral x)
  set N := IntermediateField.normalClosure BSD_K43
    (IntermediateField.adjoin BSD_K43 (s : Set BSD_Kbar43)) BSD_Kbar43 with hN
  haveI : FiniteDimensional BSD_K43 N := inferInstance
  haveI : IsGalois BSD_K43 N := inferInstance
  set B := IntermediateField.fixedField (H.map (BSD_restrictHom N)) with hB
  have hAB : IntermediateField.adjoin BSD_K43 (s : Set BSD_Kbar43) ≤ N.lift B := by
    intro x hx
    have hxN : x ∈ N := IntermediateField.le_normalClosure _ hx
    refine (IntermediateField.mem_lift ⟨x, hxN⟩).mpr ?_
    rw [hB, IntermediateField.mem_fixedField_iff]
    rintro γ ⟨h, hhH, rfl⟩
    apply Subtype.ext
    show ((BSD_restrictHom N h ⟨x, hxN⟩ : N) : BSD_Kbar43) = x
    rw [BSD_restrictHom_apply_coe]
    exact (IntermediateField.mem_fixedField_iff H x).mp (hAle hx) h hhH
  haveI : FiniteDimensional BSD_K43 (N.lift B) :=
    (IntermediateField.liftAlgEquiv B).toLinearEquiv.finiteDimensional
  calc Module.finrank BSD_K43
          (IntermediateField.adjoin BSD_K43 (s : Set BSD_Kbar43))
      ≤ Module.finrank BSD_K43 (N.lift B) :=
        IntermediateField.finrank_le_of_le_right hAB
    _ = Module.finrank BSD_K43 B :=
        (IntermediateField.liftAlgEquiv B).toLinearEquiv.finrank_eq.symm
    _ = (H.map (BSD_restrictHom N)).index := by
        rw [hB, IntermediateField.finrank_eq_fixingSubgroup_index,
          IntermediateField.fixingSubgroup_fixedField]
    _ ≤ H.index :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero H.index_ne_zero)
          (Subgroup.index_map_dvd H (BSD_restrictHom_surjective N))


/-- The subtype inclusion of an intermediate field, as a
linear map, has trivial kernel. -/
private theorem BSD_val_ker_eq_bot (L : IntermediateField BSD_K43 BSD_Kbar43) :
    (L.val.toLinearMap).ker = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  exact Subtype.ext (show (x : BSD_Kbar43) = 0 from hx)

/-- **A1-1.** The fixed field of a finite-index subgroup of
`BSD_GK` is finite-dimensional, of finrank at most the
index: bound the rank by the adjoin bound applied to
finite linearly independent subsets. -/
theorem BSD_finiteDimensional_fixedField_of_finiteIndex
    {H : Subgroup BSD_GK} [H.FiniteIndex] :
    FiniteDimensional BSD_K43 (IntermediateField.fixedField H) ∧
      Module.finrank BSD_K43 (IntermediateField.fixedField H) ≤ H.index := by
  classical
  have hbound : ∀ s : Finset (IntermediateField.fixedField H),
      (LinearIndependent BSD_K43 fun i : s => (i : IntermediateField.fixedField H)) →
      s.card ≤ H.index := by
    intro s hli
    -- the coerced family in `BSD_Kbar43`, along the subtype inclusion
    have hinj : Function.Injective
        (fun x : (IntermediateField.fixedField H) => (x : BSD_Kbar43)) :=
      fun a b h => Subtype.ext h
    set t := s.image (fun x : (IntermediateField.fixedField H) => (x : BSD_Kbar43))
      with ht
    have hli' : LinearIndependent BSD_K43
        (fun i : s => ((i : (IntermediateField.fixedField H)) : BSD_Kbar43)) := by
      have := hli.map' (IntermediateField.fixedField H).val.toLinearMap
        (BSD_val_ker_eq_bot _)
      exact this
    have hv : ∀ i : s, ((i : (IntermediateField.fixedField H)) : BSD_Kbar43) ∈
        IntermediateField.adjoin BSD_K43 (t : Set BSD_Kbar43) := by
      intro i
      apply IntermediateField.subset_adjoin
      rw [ht, Finset.coe_image]
      exact ⟨i, i.2, rfl⟩
    have hli'' : LinearIndependent BSD_K43 (fun i : s =>
        (⟨((i : (IntermediateField.fixedField H)) : BSD_Kbar43), hv i⟩ :
          (IntermediateField.adjoin BSD_K43 (t : Set BSD_Kbar43)))) :=
      LinearIndependent.of_comp
        (IntermediateField.adjoin BSD_K43 (t : Set BSD_Kbar43)).val.toLinearMap hli'
    have hfin : s.card ≤ Module.finrank BSD_K43
        (IntermediateField.adjoin BSD_K43 (t : Set BSD_Kbar43)) := by
      have h1 : Module.finrank BSD_K43 ↥(Submodule.span BSD_K43
          (Set.range fun i : s =>
            (⟨((i : (IntermediateField.fixedField H)) : BSD_Kbar43), hv i⟩ :
              (IntermediateField.adjoin BSD_K43 (t : Set BSD_Kbar43))))) = s.card := by
        rw [finrank_span_eq_card hli'', Fintype.card_coe]
      haveI : FiniteDimensional BSD_K43
          (IntermediateField.adjoin BSD_K43 (t : Set BSD_Kbar43)) :=
        IntermediateField.finiteDimensional_adjoin
          (fun x _ => Algebra.IsIntegral.isIntegral x)
      have h2 := Submodule.finrank_le (Submodule.span BSD_K43
        (Set.range fun i : s =>
          (⟨((i : (IntermediateField.fixedField H)) : BSD_Kbar43), hv i⟩ :
            (IntermediateField.adjoin BSD_K43 (t : Set BSD_Kbar43)))))
      rwa [h1] at h2
    refine hfin.trans (BSD_finrank_adjoin_le_index (H := H) ?_)
    intro x hx
    rw [ht, Finset.mem_image] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  have hrank : Module.rank BSD_K43 (IntermediateField.fixedField H) ≤
      (H.index : Cardinal) := rank_le hbound
  have hfin : Module.Finite BSD_K43 (IntermediateField.fixedField H) :=
    Module.rank_lt_aleph0_iff.mp
      (lt_of_le_of_lt hrank Cardinal.natCast_lt_aleph0)
  refine ⟨hfin, ?_⟩
  rw [Module.finrank]
  exact (Cardinal.toNat_le_toNat hrank Cardinal.natCast_lt_aleph0).trans_eq
    (Cardinal.toNat_natCast _)

/-- **A1-1.** `L_ξ := fixedField H_ξ`. -/
noncomputable def BSD_Lxi (ξ : BSD_H1_E2) : IntermediateField BSD_K43 BSD_Kbar43 :=
  IntermediateField.fixedField (BSD_Hxi ξ)

theorem BSD_Lxi_finiteDimensional (ξ : BSD_H1_E2) :
    FiniteDimensional BSD_K43 (BSD_Lxi ξ) := by
  haveI := BSD_Hxi_finiteIndex ξ
  exact BSD_finiteDimensional_fixedField_of_finiteIndex.1

/-- **A1-1.** `N(H_ξ)`: Mathlib's set normalizer of `H_ξ`. -/
noncomputable def BSD_Nxi (ξ : BSD_H1_E2) : Subgroup BSD_GK :=
  Subgroup.normalizer (BSD_Hxi ξ : Set BSD_GK)

theorem BSD_Hxi_le_normalizer (ξ : BSD_H1_E2) : BSD_Hxi ξ ≤ BSD_Nxi ξ := by
  intro g hg
  rw [BSD_Nxi, Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    exact mul_mem (mul_mem hg hh) (inv_mem hg)
  · intro hh
    have : g⁻¹ * (g * h * g⁻¹) * g ∈ BSD_Hxi ξ :=
      mul_mem (mul_mem (inv_mem hg) hh) hg
    simpa [mul_assoc] using this

/-- **A1-1, conjugation inside `H_ξ`.** For `d ∈ D₂`,
conjugation by `d` preserves `H_ξ`: the χ-value of the
conjugate is `χ(d)χ(g)χ(d)⁻¹ = χ(g) = 1`. -/
theorem BSD_mem_Hxi_conj {ξ : BSD_H1_E2} {d g : BSD_GK} (hd : d ∈ BSD_D2)
    (hg : g ∈ BSD_Hxi ξ) : d * g * d⁻¹ ∈ BSD_Hxi ξ := by
  obtain ⟨hg2, hχ⟩ := BSD_mem_Hxi.mp hg
  have hd2 : d * g * d⁻¹ ∈ BSD_D2 := mul_mem (mul_mem hd hg2) (inv_mem hd)
  refine BSD_mem_Hxi.mpr ⟨hd2, ?_⟩
  have hprod : (⟨d * g * d⁻¹, hd2⟩ : BSD_D2) =
      ⟨d, hd⟩ * ⟨g, hg2⟩ * ⟨d, hd⟩⁻¹ := by
    apply Subtype.ext
    show d * g * d⁻¹ = d * g * d⁻¹
    rfl
  rw [MonoidHom.mem_ker] at hχ ⊢
  rw [hprod, map_mul, map_mul, map_inv, hχ, mul_one, mul_inv_cancel]

/-- **A1-1.** `D₂ ≤ N(H_ξ)`, since `ker χ_ξ ⊲ D₂`. -/
theorem BSD_D2_le_normalizer_Hxi (ξ : BSD_H1_E2) : BSD_D2 ≤ BSD_Nxi ξ := by
  intro d hd
  rw [BSD_Nxi, Subgroup.mem_normalizer_iff]
  intro g
  constructor
  · exact BSD_mem_Hxi_conj hd
  · intro hg
    have h := BSD_mem_Hxi_conj (inv_mem hd) hg
    have heq : d⁻¹ * (d * g * d⁻¹) * (d⁻¹)⁻¹ = g := by group
    rwa [heq] at h

/-- **A1-1.** `H_ξ` is normal in its normalizer, in
`subgroupOf` form (the quotient `BSD_chiBarPre` lands in). -/
instance (ξ : BSD_H1_E2) : ((BSD_Hxi ξ).subgroupOf (BSD_Nxi ξ)).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer
    (BSD_Hxi_le_normalizer ξ)).mpr le_rfl

/-- **A1-1.** The factored character, pre-form: `D₂` mapped
into the normalizer quotient `N(H_ξ)/H_ξ`. -/
noncomputable def BSD_chiBarPre (ξ : BSD_H1_E2) :
    BSD_D2 →* (BSD_Nxi ξ) ⧸ ((BSD_Hxi ξ).subgroupOf (BSD_Nxi ξ)) :=
  (QuotientGroup.mk' _).comp (Subgroup.inclusion (BSD_D2_le_normalizer_Hxi ξ))

/-- **A1-1.** `ker χ̄pre = ker χ_ξ`: membership in the
`subgroupOf` is membership in `H_ξ`, which is the kernel
condition by `BSD_mem_Hxi`. -/
theorem BSD_ker_chiBarPre (ξ : BSD_H1_E2) :
    MonoidHom.ker (BSD_chiBarPre ξ) = MonoidHom.ker (BSD_chi ξ) := by
  ext d
  simp only [MonoidHom.mem_ker, BSD_chiBarPre, MonoidHom.comp_apply,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  constructor
  · intro h
    exact (BSD_mem_Hxi.mp h).2
  · intro h
    exact BSD_mem_Hxi_of_mem_ker d.2 h

/-- **A1-1.** The factored character `χ̄` on the image of
`D₂` in `N(H_ξ)/H_ξ`: `BSD_chi ξ` lifted along the kernel
identification and transported across
`QuotientGroup.quotientKerEquivRange`. -/
noncomputable def BSD_chiBar (ξ : BSD_H1_E2) :
    MonoidHom.range (BSD_chiBarPre ξ) →* Multiplicative BSD_E2 :=
  (QuotientGroup.lift _ (BSD_chi ξ) (le_of_eq (BSD_ker_chiBarPre ξ))).comp
    (QuotientGroup.quotientKerEquivRange (BSD_chiBarPre ξ)).symm.toMonoidHom

/-- **A1-1.** The factorization: `χ_ξ(d) = χ̄(d mod H_ξ)`. -/
theorem BSD_chiBar_apply (ξ : BSD_H1_E2) (d : BSD_D2) :
    BSD_chiBar ξ ⟨BSD_chiBarPre ξ d, MonoidHom.mem_range.mpr ⟨d, rfl⟩⟩ =
      BSD_chi ξ d := by
  have h1 : (QuotientGroup.quotientKerEquivRange (BSD_chiBarPre ξ))
        (QuotientGroup.mk d) =
      ⟨BSD_chiBarPre ξ d, MonoidHom.mem_range.mpr ⟨d, rfl⟩⟩ := rfl
  rw [BSD_chiBar, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← h1, MulEquiv.symm_apply_apply, QuotientGroup.lift_mk']

end Towers.BSD
