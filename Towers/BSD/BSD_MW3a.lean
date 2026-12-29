import Towers.BSD.BSD_KolyvaginGrounding
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# BSD_MW3a — finish-out item 3a: the Mordell–Weil reduction for
brick (iii) of bridge-K14

Fired under David's word 2026-12-11 ("Fire", 13:36 PST):
BUILD + GATE only. This module is banked, not landed; no landed
file is edited by it. The discharged re-gate of K13/K14 is
finish-out item 5, a separate word.

## What brick (iii) consumes (pinned from the landed module)

`BSD_K14_grounded` (§13 of `BSD_KolyvaginGrounding`) carries the
coordinate package `(ι, g, hinj)` with `[Finite ι]` as named
inputs. §12b builds the classical supplier: the coordinate type
`BSD_H1_conj = ker(1 + conj) ⧸ range(conj − 1)` — H¹ of the
cyclic group ⟨conj⟩ = Gal(K/ℚ) with coefficients in E(K), in the
discrete model — and the inflation map out of it. The finiteness
inputs brick (iii) therefore consumes are:

* `Finite BSD_H1_conj` — finiteness of that H¹ itself;
* `[Finite ι]` at the canonical coordinate `ι := BSD_H1_conj`.

Both are the one statement `Finite BSD_H1_conj`. The other half
of the package — the map `g` and the joint injectivity `hinj`,
classically the inflation–restriction identification
ker res = range (inflation) — is item 3b (the fixed-field
theorem), NOT this module, and is untouched here.

## What this module proves

The classical algebra step, in full, at this pin:

    finite generation of E(K)  ⟹  `Finite BSD_H1_conj`.

The proof is the textbook one. H¹ of a finite group with
coefficients in a finitely generated abelian group is finite:
the kernel of (1 + conj) is finitely generated (a subgroup of a
finitely generated abelian group — ℤ is Noetherian), the
quotient by range(conj − 1) stays finitely generated, and every
class is killed by 2 (for a ∈ ker(1 + conj),
2a = (1 + conj) a − (conj − 1) a = −(conj − 1) a, a boundary).
A finitely generated torsion abelian group is finite
(`AddCommGroup.finite_of_fg_torsion`, at this pin).

## What this module does NOT prove — named, not hidden

**Finite generation of E(K) itself — Mordell–Weil, programme
wall B2 — remains a named hypothesis (`hMW`) of every theorem
below.** It is not proved here, not axiomatized, and not
smuggled: both classical steps toward it are absent at this
pin. Weak Mordell–Weil (finiteness of E(K)/2E(K)) would need
finiteness of the 2-Selmer group over K; no Selmer finiteness
theorem exists in this tree or in Mathlib at v4.12.0 (the
tree's own `BSD_TorsionSha_CLOSED` header states Selmer group
theory is absent at this pin; Stage 0 carries the Selmer/Sha
sequence as a boundary form only). The height descent would
need a height theory on E(K) — quadraticity of a canonical
height and Northcott finiteness for K = ℚ(√−43); Mathlib at
v4.12.0 has no number-theory height API at all (no
`Mathlib/NumberTheory/Height` directory; the Stage 2A
Tate-limit material is a single-point certificate on the
formalize tree at v4.36.0, not a height theory on E(K)).
Building either step is a theory build of its own; this
module closes exactly the step that was closable — the
reduction of brick (iii)'s finiteness to Mordell–Weil — and
leaves the wall where it stands, named.

## Port note (2026-12-28, G1-BRICK-1)

This file is the v4.36.0 port of the module above, banked at
`k12-grounding/mw3a/BSD_MW3a.lean` (2026-12-11, pin v4.12.0).
The declarations and proofs are the original's, re-gated at
the formalize tree's pin (v4.36.0, Mathlib fc4f59e5…); the
header above is carried verbatim, including its v4.12.0-era
remarks — at this pin the height theory it names as absent
exists (`BSD_Stage2A_TateLimit`, in-tree), and the §2c
assembly that consumes `hMW` is `BSD_G1Brick1`. The `hMW`
hypothesis itself is NOT discharged here. Name repairs at
this pin: the import `Mathlib.GroupTheory.FiniteAbelian`
became `Mathlib.GroupTheory.FiniteAbelian.Basic` (the module
split into a directory); no house declaration name changed.
Two Mathlib renames are taken in current form:
`AddMonoid.IsTorsion` → `IsAddTorsion` and
`AddCommGroup.finite_of_fg_torsion` →
`AddCommGroup.finite_of_fg_isAddTorsion` (deprecated aliases
of the same definitions). One
proof repair: in `BSD_MW3a_two_nsmul` the original's first
rewrite (`← hns`, turning `2 • mk' a` into `mk' (2 • a)`)
fails at this pin — the two `•` carry different (defeq but
not syntactically equal) nsmul instances, the quotient's
canonical one vs the grounding module's custom
`AddCommGroup BSD_H1_conj` instance — so the step is routed
through a `suffices` on the `mk' (2 • a)` form, closed by
`map_nsmul` and defeq assumption matching. The mathematics
is unchanged.
-/

namespace Towers.BSD

/-- The ℤ-submodule kernel of (1 + conj), identified with the
    additive-subgroup kernel the landed module uses: the
    canonical additive equivalence of the two kernel types. -/
noncomputable def BSD_MW3a_kerEquiv :
    ↥(LinearMap.ker (AddMonoidHom.toIntLinearMap BSD_oneAddConj)) ≃+
      ↥(AddMonoidHom.ker BSD_oneAddConj) where
  toFun x := ⟨x.1, AddMonoidHom.mem_ker.mpr (by
    have h2 := x.2
    rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap] at h2
    exact h2)⟩
  invFun y := ⟨y.1, by
    rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap]
    exact AddMonoidHom.mem_ker.mp y.2⟩
  left_inv x := rfl
  right_inv y := rfl
  map_add' _ _ := rfl

/-- **Step 1 of the reduction.** The kernel of (1 + conj) in
    E(K) is finitely generated if E(K) is: a subgroup of a
    finitely generated abelian group is finitely generated
    (ℤ is Noetherian), read through the ℤ-module kernel. -/
theorem BSD_MW3a_fg_ker (hMW : AddGroup.FG (BSD_E143Points BSD_K43)) :
    AddGroup.FG ↥(AddMonoidHom.ker BSD_oneAddConj) := by
  haveI : Module.Finite ℤ (BSD_E143Points BSD_K43) :=
    Module.Finite.iff_addGroup_fg.mpr hMW
  haveI : Module.Finite ℤ
      ↥(LinearMap.ker (AddMonoidHom.toIntLinearMap BSD_oneAddConj)) :=
    inferInstance
  haveI : AddGroup.FG
      ↥(LinearMap.ker (AddMonoidHom.toIntLinearMap BSD_oneAddConj)) :=
    Module.Finite.iff_addGroup_fg.mp inferInstance
  exact AddGroup.fg_of_surjective (f := BSD_MW3a_kerEquiv.toAddMonoidHom)
    BSD_MW3a_kerEquiv.surjective

/-- **Step 2 of the reduction.** `BSD_H1_conj` is finitely
    generated if E(K) is: finite generation passes to the
    quotient by range(conj − 1). -/
theorem BSD_MW3a_fg_H1_conj (hMW : AddGroup.FG (BSD_E143Points BSD_K43)) :
    AddGroup.FG BSD_H1_conj := by
  haveI := BSD_MW3a_fg_ker hMW
  exact inferInstanceAs (AddGroup.FG
    (↥(AddMonoidHom.ker BSD_oneAddConj) ⧸ AddMonoidHom.range BSD_conjDiff))

/-- **Step 3 of the reduction.** Every class of
    `BSD_H1_conj` is killed by 2: for a ∈ ker(1 + conj),
    2a = (1 + conj) a − (conj − 1) a = −(conj − 1) a, and
    (conj − 1) a is a boundary by construction
    (`BSD_conjDiff`). -/
theorem BSD_MW3a_two_nsmul (x : BSD_H1_conj) : 2 • x = 0 := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective
    (AddMonoidHom.range BSD_conjDiff) x
  suffices h : (QuotientAddGroup.mk' (AddMonoidHom.range BSD_conjDiff)) (2 • a) = 0 by
    rwa [map_nsmul] at h
  rw [QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]
  refine AddMonoidHom.mem_range.mpr ⟨-a.1, ?_⟩
  have ha : BSD_oneAddConj a.1 = 0 := AddMonoidHom.mem_ker.mp a.2
  have hconj : BSD_conjAction a.1 = -a.1 :=
    eq_neg_of_add_eq_zero_right (by rwa [BSD_oneAddConj_apply] at ha)
  apply Subtype.ext
  show (BSD_conjDiff (-a.1)).1 = (2 • a).1
  have h2 : (2 • a).1 = a.1 + a.1 := by simp [two_nsmul]
  rw [BSD_conjDiff_apply, map_neg, hconj, h2]
  abel

/-- `BSD_H1_conj` is a torsion group: every element has
    finite order (order dividing 2, by `BSD_MW3a_two_nsmul`). -/
theorem BSD_MW3a_isTorsion : IsAddTorsion BSD_H1_conj :=
  fun x => isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨2, by norm_num, BSD_MW3a_two_nsmul x⟩

/-- **Item 3a's theorem — the finiteness brick (iii) consumes,
    reduced to Mordell–Weil.** If E(K) is finitely generated
    as an abelian group (the named hypothesis `hMW`:
    Mordell–Weil for the tree's 143 curve over K = ℚ(√−43),
    programme wall B2, NOT proved in this module), then
    H¹(⟨conj⟩, E(K)) in the landed module's discrete model is
    finite. This single statement is both finiteness inputs of
    brick (iii): `Finite BSD_H1_conj` itself, and the
    `[Finite ι]` instance at the canonical coordinate
    `ι := BSD_H1_conj`. The remaining half of the coordinate
    package — `g` and `hinj`, the inflation–restriction
    identification — is item 3b and is not touched here. -/
theorem BSD_MW3a_finite_H1_conj
    (hMW : AddGroup.FG (BSD_E143Points BSD_K43)) :
    Finite BSD_H1_conj := by
  haveI := BSD_MW3a_fg_H1_conj hMW
  exact AddCommGroup.finite_of_fg_isAddTorsion _ BSD_MW3a_isTorsion

end Towers.BSD
