import Towers.BSD.BSD_VAN_ChiLevelClosure
import Towers.BSD.BSD_VAN_Assembly

/-!
# VAN / B-I1 — the continuity predicate and its χ-LEVEL consumption

B-I1 programme (David Fox's ruling 2, T-MEP
2027-01-01 17:39 PST); build record
`BUILD-COMPOSITION-RECORD-2027-01-01.md` §18; design
`out/BI1-LANE1C-DESIGN.md`; brick census
`out/BI1-LANE1B-CENSUS.md`.

This module lands the CONDITIONAL half of the
χ-LEVEL input, gated: a minimal continuity predicate
for abstract cocycles (finite-layer vanishing, the
K43 port of the landed `BSD_ContCocycle_Q`), and the
exact consumption chain

  predicate(ξ) ⟹ (layer fixing subgroup in `D₂`)
  ≤ ker χ_ξ ⟹ ker χ_ξ open ⟹ `BSD_ChiLevel ξ`

through §8's landed `BSD_chiLevel_of_ker_isOpen`.
The remaining input is named, not asserted:
`BSD_SelmerContE2` — every Selmer class is
continuous. §11's probe shows it does not follow
from `BSD_Selmer2`'s definition as written; in the
census's notation it is the uniform-layer statement
U(ξ), programme-level new theory. Nothing here
asserts it.
-/

namespace Towers.BSD

open NumberField IntermediateField WeierstrassCurve Polynomial
open scoped Pointwise

noncomputable section

/-- **Continuity of an abstract cocycle (K43 form).**
A set-theoretic E[2]-cocycle is continuous (Krull)
if it vanishes on the fixing subgroup of some
finite Galois layer — it is inflated from that
layer. Port of `BSD_ContCocycle_Q`
(`BSD_SchaeferContinuous.lean`) to the K43 model.
The layer's finiteness/Galois data are carried as
components, following the ℚ-model def. -/
def BSD_ContCocycleE2 (f : BSD_cocycleSubgroupE2) : Prop :=
  ∃ N : IntermediateField BSD_K43 BSD_Kbar43,
    FiniteDimensional BSD_K43 N ∧ IsGalois BSD_K43 N ∧
    ∀ σ : BSD_GK, σ ∈ N.fixingSubgroup → f.1 σ = 0

/-- **Continuity of a class.** An abstract `H¹`
class is continuous if some representing cocycle
is. (The kernel of `χ_ξ` is representative-
independent by the landed `BSD_chi_eq_of_rep`, so
this existential form is the one consumption
eats.) -/
def BSD_ContClassE2 (ξ : BSD_H1_E2) : Prop :=
  ∃ f : BSD_cocycleSubgroupE2, BSD_ContCocycleE2 f ∧
    QuotientAddGroup.mk' _ f = ξ

/-- **The B-I1 input, named.** Every Selmer class
is continuous. This is a design name for the
missing input — it is NOT asserted anywhere in
this module, and §11's probe shows it does not
follow from `BSD_Selmer2`'s definition as
written. -/
def BSD_SelmerContE2 : Prop :=
  ∀ ξ : BSD_H1_E2, ξ ∈ BSD_Selmer2 → BSD_ContClassE2 ξ

/-- **L1 — the containment.** If `f` represents
`ξ` and vanishes on `N.fixingSubgroup`, then the
layer's fixing subgroup, read inside `BSD_D2`,
lies in `ker χ_ξ`. Checked against the
construction of `BSD_chi` as written, through the
landed `BSD_chi_eq_of_rep`,
`BSD_cocycleD2_homFun_apply`, and
`BSD_restrictCocycleE2_apply`: at
`d ∈ N.fixingSubgroup` the restricted cocycle
takes the value `f.1 d.1 = 0`. -/
theorem BSD_fixingSubgroup_subgroupOf_le_ker_chi
    (ξ : BSD_H1_E2) (f : BSD_cocycleSubgroupE2)
    (hf : QuotientAddGroup.mk' _ f = ξ)
    (N : IntermediateField BSD_K43 BSD_Kbar43)
    (hvan : ∀ σ : BSD_GK, σ ∈ N.fixingSubgroup → f.1 σ = 0) :
    (N.fixingSubgroup).subgroupOf BSD_D2 ≤
      MonoidHom.ker (BSD_chi ξ) := by
  intro d hd
  have hd' : (d : BSD_GK) ∈ N.fixingSubgroup := hd
  rw [MonoidHom.mem_ker]
  calc BSD_chi ξ d
      = BSD_cocycleD2_homFun (BSD_restrictCocycleE2 BSD_D2 f) d := by
        rw [BSD_chi_eq_of_rep ξ f hf]
    _ = Multiplicative.ofAdd
          ((BSD_restrictCocycleE2 BSD_D2 f).1 d) :=
        BSD_cocycleD2_homFun_apply _ _
    _ = Multiplicative.ofAdd (f.1 (d : BSD_GK)) := rfl
    _ = Multiplicative.ofAdd 0 := by rw [hvan _ hd']
    _ = 1 := rfl

/-- **The consumption (L1+L2+L3+L4).** A
continuous class satisfies χ-LEVEL: the layer's
fixing subgroup is open in `BSD_GK`
(`IntermediateField.fixingSubgroup_isOpen`),
hence open read inside `BSD_D2`
(`Subgroup.subgroupOf_isOpen`); a subgroup
containing it is open (`Subgroup.isOpen_mono`);
and §8's landed bridge
`BSD_chiLevel_of_ker_isOpen` closes. No
finite-index⇒closed step is used anywhere — the
predicate supplies an *open* subgroup below the
kernel. -/
theorem BSD_chiLevel_of_contClass (ξ : BSD_H1_E2)
    (hξ : BSD_ContClassE2 ξ) : BSD_ChiLevel ξ := by
  obtain ⟨f, ⟨N, hNfin, hNgal, hvan⟩, hf⟩ := hξ
  haveI : FiniteDimensional BSD_K43 N := hNfin
  haveI : IsGalois BSD_K43 N := hNgal
  have hL1 := BSD_fixingSubgroup_subgroupOf_le_ker_chi
    ξ f hf N hvan
  have hL2 : IsOpen
      (((N.fixingSubgroup).subgroupOf BSD_D2 :
        Subgroup BSD_D2) : Set BSD_D2) :=
    Subgroup.subgroupOf_isOpen BSD_D2 N.fixingSubgroup
      (IntermediateField.fixingSubgroup_isOpen N)
  have hL3 : IsOpen
      ((MonoidHom.ker (BSD_chi ξ) : Subgroup BSD_D2) :
        Set BSD_D2) :=
    Subgroup.isOpen_mono hL1 hL2
  exact BSD_chiLevel_of_ker_isOpen ξ hL3

/-- **Consumption at Selmer classes.** The named
input `BSD_SelmerContE2` discharges χ-LEVEL at
exactly the classes the production consumes.
Conditional on its face: the input is a
hypothesis, not a theorem of this module. -/
theorem BSD_chiLevel_selmer_of_selmerCont
    (h : BSD_SelmerContE2) :
    ∀ ξ : BSD_H1_E2, ξ ∈ BSD_Selmer2 → BSD_ChiLevel ξ :=
  fun ξ hξ => BSD_chiLevel_of_contClass ξ (h ξ hξ)

/-- **Consumption at the assembly socket.** If
every abstract class is continuous, SOCKET-χ
(`BSD_SocketChiLevel`, the assembly's ∀-form)
is discharged, through the same chain. The
hypothesis is strictly stronger than
`BSD_SelmerContE2`; both are named inputs, and
neither is asserted here. -/
theorem BSD_socketChiLevel_of_contClass_all
    (h : ∀ ξ : BSD_H1_E2, BSD_ContClassE2 ξ) :
    BSD_SocketChiLevel :=
  fun ξ => BSD_chiLevel_of_contClass ξ (h ξ)

end

end Towers.BSD
