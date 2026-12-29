import Towers.BSD.BSD_SchaeferBetaBridge
import Towers.BSD.BSD_KolyvaginGrounding

/-!
# (β-3): the local restriction square for the extracted hom

For a subgroup `D ≤ G_ℚ` and a global E[2]-cocycle `f`, the
extracted Fix(E[2])-hom of `f` is compatible with restriction
to `D`: at an element `τ` of `Fix(E[2]) ⊓ D`, the extracted
value `(BSD_extractedHom_Q f) τ` is the value at `τ` of the
cocycle restricted to `D`. Consequently the extracted value
at such a `τ` depends only on the local class
`BSD_restrictionE2_Q D (mk' f)`: two global cocycles with
the same restriction to `D` have the same extracted value
at every `τ ∈ Fix(E[2]) ⊓ D` (a local coboundary is a
coboundary of an E[2] point, and `τ` fixes E[2] pointwise).
Specialized to `D = BSD_decompGroup_Q 𝔮.1`, this is the
compatibility the detecting-place route (S-B2) reads its
local values through.

Honesty: model-internal. This is a compatibility statement
only — no continuity, no Selmer content, no detection
existence is asserted here. No (KLG)/(GEN₂) content.
-/

namespace Towers.BSD

/-- **The restriction square (cocycle level)**: for
    `τ ∈ Fix(E[2]) ⊓ D`, the extracted hom of `f` at the
    Fix-component of `τ` is the `D`-restricted cocycle of
    `f` at the `D`-component of `τ`, read through
    `Multiplicative.ofAdd`. Both sides are the value
    `f.1 τ.1` of the global cocycle. -/
theorem BSD_extractedHom_restrict_square_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (f : BSD_cocycleSubgroupE2_Q)
    (τ : ↥(BSD_FixSubgroup_Q ⊓ D)) :
    (BSD_extractedHom_Q f) ⟨τ.1, (Subgroup.mem_inf.mp τ.2).1⟩
      = Multiplicative.ofAdd
          ((BSD_restrictCocycleE2_Q D f).1
            ⟨τ.1, (Subgroup.mem_inf.mp τ.2).2⟩) := by
  have hF : (BSD_restrictCocycleE2_Q BSD_FixSubgroup_Q f).1
        ⟨τ.1, (Subgroup.mem_inf.mp τ.2).1⟩ = f.1 τ.1 :=
    Subtype.ext (BSD_restrictCocycleE2_Q_apply _ _ _)
  have hD : (BSD_restrictCocycleE2_Q D f).1
        ⟨τ.1, (Subgroup.mem_inf.mp τ.2).2⟩ = f.1 τ.1 :=
    Subtype.ext (BSD_restrictCocycleE2_Q_apply _ _ _)
  show Multiplicative.ofAdd
      ((BSD_restrictCocycleE2_Q BSD_FixSubgroup_Q f).1
        ⟨τ.1, (Subgroup.mem_inf.mp τ.2).1⟩)
    = Multiplicative.ofAdd
      ((BSD_restrictCocycleE2_Q D f).1
        ⟨τ.1, (Subgroup.mem_inf.mp τ.2).2⟩)
  rw [hF, hD]

/-- **Determination by the local class**: if two global
    cocycles have the same restriction to `D` in
    `H¹(D, E[2])`, their extracted homs agree at every
    `τ ∈ Fix(E[2]) ⊓ D`. The difference cocycle restricts
    to a local coboundary of an E[2] point `R`, whose
    value at `τ` is `τR − R = 0` since `τ` fixes E[2]
    pointwise. -/
theorem BSD_extractedHom_eq_of_restrictionE2_eq_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (f g : BSD_cocycleSubgroupE2_Q)
    (h : BSD_restrictionE2_Q D (QuotientAddGroup.mk' _ f)
       = BSD_restrictionE2_Q D (QuotientAddGroup.mk' _ g))
    (τ : ↥(BSD_FixSubgroup_Q ⊓ D)) :
    (BSD_extractedHom_Q f) ⟨τ.1, (Subgroup.mem_inf.mp τ.2).1⟩
      = (BSD_extractedHom_Q g)
          ⟨τ.1, (Subgroup.mem_inf.mp τ.2).1⟩ := by
  rw [BSD_restrictionE2_Q_mk', BSD_restrictionE2_Q_mk'] at h
  have hsub : BSD_restrictCocycleE2_Q D f
        - BSD_restrictCocycleE2_Q D g
      ∈ AddMonoidHom.range (BSD_coboundaryOfE2_Q D) :=
    QuotientAddGroup.eq_iff_sub_mem.mp h
  rw [← map_sub] at hsub
  obtain ⟨R, hR⟩ := AddMonoidHom.mem_range.mp hsub
  have hval : (BSD_restrictCocycleE2_Q D (f - g)).1
        ⟨τ.1, (Subgroup.mem_inf.mp τ.2).2⟩ = 0 := by
    rw [← hR]
    show BSD_galoisActionE2_Q τ.1 R - R = 0
    rw [(Subgroup.mem_inf.mp τ.2).1 R, sub_self]
  have hfg : (BSD_extractedHom_Q (f - g))
        ⟨τ.1, (Subgroup.mem_inf.mp τ.2).1⟩ = 1 := by
    have hsq := BSD_extractedHom_restrict_square_Q D (f - g) τ
    rw [hval] at hsq
    exact hsq.trans ofAdd_zero
  have hdecomp : f = (f - g) + g := (sub_add_cancel f g).symm
  calc (BSD_extractedHom_Q f)
        ⟨τ.1, (Subgroup.mem_inf.mp τ.2).1⟩
      = (BSD_extractedHom_Q ((f - g) + g))
          ⟨τ.1, (Subgroup.mem_inf.mp τ.2).1⟩ := by conv_lhs => rw [hdecomp]
    _ = (BSD_extractedHom_Q (f - g))
            ⟨τ.1, (Subgroup.mem_inf.mp τ.2).1⟩
          * (BSD_extractedHom_Q g)
            ⟨τ.1, (Subgroup.mem_inf.mp τ.2).1⟩ := by
          rw [BSD_extractedHom_add_Q, MonoidHom.mul_apply]
    _ = (BSD_extractedHom_Q g)
          ⟨τ.1, (Subgroup.mem_inf.mp τ.2).1⟩ := by
          rw [hfg, one_mul]

/-- **The restriction square at a place**: the square of
    `BSD_extractedHom_restrict_square_Q` at
    `D = BSD_decompGroup_Q 𝔮.1`. -/
theorem BSD_extractedHom_restrict_decomp_square_Q
    (𝔮 : BSD_PlaceQ) (f : BSD_cocycleSubgroupE2_Q)
    (τ : ↥(BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)) :
    (BSD_extractedHom_Q f) ⟨τ.1, (Subgroup.mem_inf.mp τ.2).1⟩
      = Multiplicative.ofAdd
          ((BSD_restrictCocycleE2_Q (BSD_decompGroup_Q 𝔮.1) f).1
            ⟨τ.1, (Subgroup.mem_inf.mp τ.2).2⟩) :=
  BSD_extractedHom_restrict_square_Q _ f τ

/-- **Determination by the local class at a place**: if
    two global cocycles have the same restriction to the
    decomposition group at `𝔮`, their extracted homs
    agree at every `τ ∈ Fix(E[2]) ⊓ decomp(𝔮)`. -/
theorem BSD_extractedHom_eq_of_restriction_decomp_Q
    (𝔮 : BSD_PlaceQ) (f g : BSD_cocycleSubgroupE2_Q)
    (h : BSD_restrictionE2_Q (BSD_decompGroup_Q 𝔮.1)
          (QuotientAddGroup.mk' _ f)
        = BSD_restrictionE2_Q (BSD_decompGroup_Q 𝔮.1)
          (QuotientAddGroup.mk' _ g))
    (τ : ↥(BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)) :
    (BSD_extractedHom_Q f) ⟨τ.1, (Subgroup.mem_inf.mp τ.2).1⟩
      = (BSD_extractedHom_Q g)
          ⟨τ.1, (Subgroup.mem_inf.mp τ.2).1⟩ :=
  BSD_extractedHom_eq_of_restrictionE2_eq_Q _ f g h τ

end Towers.BSD
