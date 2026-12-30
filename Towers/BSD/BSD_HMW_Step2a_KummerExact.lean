import Towers.BSD.BSD_HMW_Step2a_TorsionFinite
import Towers.BSD.BSD_HMW_Step2a_KummerHom
import Towers.BSD.BSD_G1Brick1

/-!
# BSD_HMW_Step2a_KummerExact — K3 sprint, Items 2c + 3

Item 2c: the global Kummer domain at `⊤` is exactly the
⊤-fixed points — the range condition in
`BSD_kummerDomain ⊤ = BSD_fixedPoints ⊤ ⊓ range BSD_twoHom`
is vacuous by Item 2b (`BSD_two_surjective`) — so Item 2a's
identification assembles into an additive equivalence
`BSD_kummerDomainEquiv : E(K43) ≃+ ↥(BSD_kummerDomain ⊤)`,
and the bundled Kummer hom of Item 1 transports to a hom
`BSD_kummerHomK43 : E(K43) →+ BSD_H1_E2` out of the
K43-points, landing in `BSD_Selmer2` (the model's
`BSD_kummerClassGlobal_mem_selmer2`).

Item 3: Kummer exactness at the K43-points, and the
deliverable assembly. `BSD_kummerClassGlobal_eq_zero_iff`:
a global Kummer class vanishes if and only if its point is
twice a ⊤-fixed point — if the class vanishes, the Kummer
cocycle of the chosen halving `Q₀` is a coboundary
`σ ↦ σT − T`, and `Q₀ − T` is the required fixed halving;
if `2R = x` with `R` fixed, the cocycle of any halving is
the coboundary of `Q₀ − R ∈ E[2]`. Transported along the
identification: `BSD_ker_kummerHomK43`,
`ker BSD_kummerHomK43 = range (nsmulAddMonoidHom 2)` on
E(K43). Hence (first isomorphism theorem) finiteness of
`BSD_Selmer2` — the Item 4 input — gives the §2a deliverable
`Finite (E(K43) ⧸ (nsmulAddMonoidHom 2).range)`, and with it
`Finite BSD_H1_conj` by the landed G1 consumer
`BSD_G1_finite_H1_conj`, in hypothesis form: the assembly
fires the moment Item 4 lands.
-/

namespace Towers.BSD

open Classical in
/-- Item 2c, range half: doubling on E(K̄) is onto, so its
    range is the top subgroup. -/
theorem BSD_range_twoHom_top : AddMonoidHom.range BSD_twoHom = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro P
  obtain ⟨Q, hQ⟩ := BSD_two_surjective P
  exact AddMonoidHom.mem_range.mpr ⟨Q, hQ⟩

open Classical in
/-- Item 2c: the global Kummer domain is exactly the
    ⊤-fixed points. -/
theorem BSD_kummerDomain_top_eq :
    BSD_kummerDomain ⊤ = BSD_fixedPoints ⊤ := by
  show BSD_fixedPoints ⊤ ⊓ AddMonoidHom.range BSD_twoHom = BSD_fixedPoints ⊤
  rw [BSD_range_twoHom_top, inf_top_eq]

open Classical in
/-- Base change of points, landed in the global Kummer
    domain. -/
noncomputable def BSD_kummerDomainHom :
    BSD_E143Points BSD_K43 →+ ↥(BSD_kummerDomain ⊤) :=
  BSD_baseChangePointHom.codRestrict (BSD_kummerDomain ⊤)
    (fun P => BSD_mem_kummerDomain.mpr
      ⟨fun σ => BSD_galoisAction_baseChange σ.1 P, BSD_two_surjective _⟩)

open Classical in
/-- The Kummer-domain hom is injective. -/
theorem BSD_kummerDomainHom_injective :
    Function.Injective BSD_kummerDomainHom := by
  intro P Q h
  apply BSD_baseChangePointHom_injective
  have h2 := congrArg Subtype.val h
  exact h2

open Classical in
/-- The Kummer-domain hom is surjective: a Kummer-domain
    point is ⊤-fixed, hence a base change by Item 2a. -/
theorem BSD_kummerDomainHom_surjective :
    Function.Surjective BSD_kummerDomainHom := by
  intro x
  have hx : x.1 ∈ BSD_fixedPoints ⊤ := (AddSubgroup.mem_inf.mp x.2).1
  obtain ⟨P, hP⟩ := BSD_fixedPointHom_surjective ⟨x.1, hx⟩
  refine ⟨P, ?_⟩
  apply Subtype.ext
  have h2 := congrArg Subtype.val hP
  rwa [BSD_fixedPointHom_val] at h2

open Classical in
/-- Item 2c assembly: the K43-points are exactly the global
    Kummer domain, as additive groups. -/
noncomputable def BSD_kummerDomainEquiv :
    BSD_E143Points BSD_K43 ≃+ ↥(BSD_kummerDomain ⊤) :=
  AddEquiv.ofBijective BSD_kummerDomainHom
    ⟨BSD_kummerDomainHom_injective, BSD_kummerDomainHom_surjective⟩

open Classical in
/-- The assembled identification, read in the ambient point
    group, is base change. -/
theorem BSD_kummerDomainEquiv_val (P : BSD_E143Points BSD_K43) :
    (BSD_kummerDomainEquiv P).1 = BSD_baseChangePointHom P :=
  rfl

open Classical in
/-- The Kummer hom on the K43-points: Item 1's bundled
    global Kummer hom transported along the identification. -/
noncomputable def BSD_kummerHomK43 :
    BSD_E143Points BSD_K43 →+ BSD_H1_E2 :=
  BSD_kummerHomGlobal.comp BSD_kummerDomainEquiv.toAddMonoidHom

open Classical in
/-- The Kummer hom on K43-points is the global Kummer class
    of the identified point. -/
theorem BSD_kummerHomK43_apply (P : BSD_E143Points BSD_K43) :
    BSD_kummerHomK43 P = BSD_kummerClassGlobal (BSD_kummerDomainEquiv P) :=
  BSD_kummerHomGlobal_apply _

open Classical in
/-- The Kummer hom on K43-points lands in the Selmer group. -/
theorem BSD_kummerHomK43_mem_selmer2 (P : BSD_E143Points BSD_K43) :
    BSD_kummerHomK43 P ∈ BSD_Selmer2 := by
  rw [BSD_kummerHomK43_apply]
  exact BSD_kummerClassGlobal_mem_selmer2 _

open Classical in
/-- Item 3, domain form: a global Kummer class vanishes if
    and only if its point is twice a ⊤-fixed point. -/
theorem BSD_kummerClassGlobal_eq_zero_iff {x : BSD_kummerDomain ⊤} :
    BSD_kummerClassGlobal x = 0 ↔
      ∃ R : BSD_E143Points BSD_Kbar43, R ∈ BSD_fixedPoints ⊤ ∧
        (2 : ℕ) • R = x.1 := by
  constructor
  · intro h
    have hmem : BSD_kummerCocycleGlobal x ∈
        AddMonoidHom.range BSD_coboundaryE2 := by
      have h2 : QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal x) = 0 := h
      rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h2
    obtain ⟨T, hT⟩ := hmem
    set R := BSD_kummerHalving ⊤ x - T.1 with hR
    have hRfix : ∀ σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43,
        BSD_galoisAction σ R = R := by
      intro σ
      have hσ : BSD_galoisAction σ (BSD_kummerHalving ⊤ x) - BSD_kummerHalving ⊤ x
          = BSD_galoisAction σ T.1 - T.1 := by
        have h1 : ((BSD_coboundaryE2 T).1 σ).1 =
            ((BSD_kummerCocycleGlobal x).1 σ).1 := by rw [hT]
        rw [BSD_coboundaryE2_apply, BSD_kummerCocycleGlobal_apply] at h1
        exact h1.symm
      have e : BSD_galoisAction σ R =
          (BSD_galoisAction σ (BSD_kummerHalving ⊤ x) - BSD_kummerHalving ⊤ x)
            - (BSD_galoisAction σ T.1 - T.1) + R := by
        rw [hR, map_sub]
        abel
      rwa [hσ, sub_self, zero_add] at e
    refine ⟨R, BSD_mem_fixedPoints.mpr (fun σ => hRfix σ.1), ?_⟩
    rw [hR, BSD_two_smul_sub, BSD_two_smul_kummerHalving,
      BSD_mem_E2.mp T.2, sub_zero]
  · rintro ⟨R, hRfix, h2R⟩
    have hT0 : BSD_kummerHalving ⊤ x - R ∈ BSD_E2 := by
      rw [BSD_mem_E2, BSD_two_smul_sub, BSD_two_smul_kummerHalving, h2R, sub_self]
    have hmem : BSD_kummerCocycleGlobal x ∈
        AddMonoidHom.range BSD_coboundaryE2 := by
      refine ⟨⟨BSD_kummerHalving ⊤ x - R, hT0⟩, ?_⟩
      ext σ
      simp only [BSD_coboundaryE2_apply, BSD_kummerCocycleGlobal_apply, map_sub,
        BSD_mem_fixedPoints.mp hRfix ⟨σ, Subgroup.mem_top σ⟩]
      abel
    show QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal x) = 0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact hmem

open Classical in
/-- Item 3: the kernel of the Kummer hom on E(K43) is
    exactly the range of doubling there. -/
theorem BSD_ker_kummerHomK43 :
    AddMonoidHom.ker BSD_kummerHomK43 =
      AddMonoidHom.range
        (nsmulAddMonoidHom (α := BSD_E143Points BSD_K43) 2) := by
  ext P
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hP
    rw [BSD_kummerHomK43_apply] at hP
    obtain ⟨R, hRfix, h2R⟩ := BSD_kummerClassGlobal_eq_zero_iff.mp hP
    obtain ⟨S, hS⟩ := BSD_fixedPointHom_surjective ⟨R, hRfix⟩
    have hSR : BSD_baseChangePointHom S = R := by
      have h2 := congrArg Subtype.val hS
      rwa [BSD_fixedPointHom_val] at h2
    refine ⟨S, ?_⟩
    apply BSD_baseChangePointHom_injective
    show BSD_baseChangePointHom
        ((nsmulAddMonoidHom (α := BSD_E143Points BSD_K43) 2) S) =
      BSD_baseChangePointHom P
    show BSD_baseChangePointHom ((2 : ℕ) • S) = BSD_baseChangePointHom P
    rw [map_nsmul, hSR, ← BSD_kummerDomainEquiv_val]
    exact h2R
  · rintro ⟨S, hS⟩
    rw [BSD_kummerHomK43_apply]
    apply BSD_kummerClassGlobal_eq_zero_iff.mpr
    refine ⟨BSD_baseChangePointHom S, (BSD_fixedPointHom S).2, ?_⟩
    have hPS : P = (2 : ℕ) • S := hS.symm
    rw [BSD_kummerDomainEquiv_val, hPS]
    exact (map_nsmul BSD_baseChangePointHom 2 S).symm

open Classical in
/-- Item 3, deliverable assembly: finiteness of the Selmer
    group gives finiteness of `E(K43) ⧸ 2·E(K43)`, the §2a
    deliverable, by the first isomorphism theorem applied
    to the Kummer hom (kernel = doubles, range ⊆ Selmer). -/
theorem BSD_finite_quotient_of_finite_selmer (h : Finite BSD_Selmer2) :
    Finite (BSD_E143Points BSD_K43 ⧸
      (nsmulAddMonoidHom (α := BSD_E143Points BSD_K43) 2).range) := by
  have hle : AddMonoidHom.range BSD_kummerHomK43 ≤ BSD_Selmer2 := by
    intro x hx
    obtain ⟨P, hP⟩ := hx
    rw [← hP]
    exact BSD_kummerHomK43_mem_selmer2 P
  haveI : Finite ↥(AddMonoidHom.range BSD_kummerHomK43) :=
    Finite.of_injective
      (fun x : ↥(AddMonoidHom.range BSD_kummerHomK43) =>
        (⟨x.1, hle x.2⟩ : ↥BSD_Selmer2))
      (fun a b hab => by
        have hab' : (⟨a.1, hle a.2⟩ : ↥BSD_Selmer2) = ⟨b.1, hle b.2⟩ := hab
        have hab2 : a.1 = b.1 := by
          have h3 := congrArg (fun z : ↥BSD_Selmer2 => z.1) hab'
          exact h3
        exact Subtype.ext hab2)
  have hfin2 : Finite (BSD_E143Points BSD_K43 ⧸
      AddMonoidHom.ker BSD_kummerHomK43) :=
    Finite.of_injective
      (QuotientAddGroup.quotientKerEquivRange BSD_kummerHomK43).toEquiv
      (QuotientAddGroup.quotientKerEquivRange BSD_kummerHomK43).toEquiv.injective
  rwa [BSD_ker_kummerHomK43] at hfin2

open Classical in
/-- The §2a deliverable in FiniteIndex form, from Selmer
    finiteness. -/
theorem BSD_K3_finiteIndex (h : Finite BSD_Selmer2) :
    (nsmulAddMonoidHom (α := BSD_E143Points BSD_K43) 2).range.FiniteIndex := by
  haveI := BSD_finite_quotient_of_finite_selmer h
  exact AddSubgroup.finiteIndex_of_finite_quotient

open Classical in
/-- The K-14 G1 input, from Selmer finiteness: finiteness
    of `BSD_H1_conj`, through the landed G1 consumer. -/
theorem BSD_K3_finite_H1_conj (h : Finite BSD_Selmer2) : Finite BSD_H1_conj :=
  BSD_G1_finite_H1_conj (BSD_finite_quotient_of_finite_selmer h)

end Towers.BSD
