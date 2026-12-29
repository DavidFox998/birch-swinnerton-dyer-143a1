import Towers.BSD.BSD_Stage2A_TateLimit
import Towers.BSD.BSD_KolyvaginGrounding
import Towers.BSD.BSD_MW3a

/-!
# BSD_G1Brick1 — G1-BRICK-1: the §2c input assembly at v4.36.0

Fired under David's word 2026-12-28 ("Fire G1-BRICK-1, and the
H3 consumer-form statement", 18:35 PST; build go-ahead for this
tree 19:57 PST). Design: SCOPE-G1-RESCOPE-RECORD-2026-12-28.md
and BUILD-G1-BRICK1-RECORD-2026-12-28.md (k12-grounding/k14/).
Pin: v4.36.0, Mathlib fc4f59e5….

## What this brick does

The §2c assembly of the hMW programme, at this pin. Mathlib's
descent machine `AddCommGroup.fg_of_descent'` turns weak
Mordell–Weil for one group — `(nsmulAddMonoidHom 2).range
.FiniteIndex`, the subgroup of doubles having finite index —
plus a nonnegative height with an approximate parallelogram law
and the Northcott property, into `AddGroup.FG` of that group.
For `G := BSD_E143Points BSD_K43` the height inputs are
TateLimit's Néron–Tate height (`BSD_Stage2A_TateLimit`), whose
parallelogram law is exact, so the machine is fed with
`C := 0`. Composed with the ported MW3a reduction
(`BSD_MW3a`), the brick delivers the exact §2a deliverable:

    `Finite (BSD_E143Points BSD_K43 ⧸ (nsmulAddMonoidHom 2).range)`
      ⟹ `Finite BSD_H1_conj`

— all remaining G1 content converted into the single
FiniteIndex input, before any port volume is commissioned.
The FiniteIndex input itself is NOT proved here: it is the
§2a deliverable, supplied by the Selmer-finiteness assembly
(Route 1 brick (ii) of the re-scope), which is a separate fire.

## Two measured notes

* **(b5) is transport, not defeq.** At this pin
  `BSD_E143Points BSD_K43` is NOT definitionally
  `E143KPoints`: the base change `BSD_E143.baseChange BSD_K43`
  does not reduce to `E143K` (the `algebraMap ℚ (AdjoinRoot …)`
  coefficients do not compute through). The identification is
  therefore a proved curve equality (`BSD_G1_curve_eq`, by
  `ext` + the `map_aᵢ` simp set) and an `AddEquiv` cast along
  it (`BSD_G1_pointEquiv`), exactly the fallback the design
  banked. The height on the bridge's point group is
  TateLimit's height composed with that equiv.
* **The §2a form's `2 • ⊤`.** The Dec-11 scoping writes the
  deliverable as `Finite (… ⧸ (2 • ⊤))`. At this pin there is
  no `SMul ℕ (AddSubgroup G)` instance (measured: synthesis
  fails), so the subgroup of doubles is carried in its
  canonical form `(nsmulAddMonoidHom 2).range` — the same
  subgroup `2 • ⊤` denoted there, and the very subgroup
  `fg_of_descent'` consumes.

## The H3 consumer-form socket

The module closes with `BSD_H3_hermite_galois_form`: the
frozen HERMITÉ-K(d, S) (HERMITE-SCOPING-2026-12-11.md §1)
restricted to Galois intermediate fields — the form under
which the landed wild bound (c) assembles, per
STOPPED-H3-RECORD-2026-12-17 — stated by David's fire as a
named Prop socket. It is NOT proved in this brick, and
nothing in this brick (or anywhere) cites it as discharged;
its assembly proof is Route 1 brick (i) of the re-scope, a
separate fire. The frozen HERMITE-K is untouched.

No `axiom`, no `opaque`, no `sorry`, no `native_decide` in
this file.
-/

namespace Towers.BSD

/-- **(b5), the curve identification, proved.** The bridge's
    curve `BSD_E143` base-changed to `BSD_K43` is TateLimit's
    curve `E143K` — as a proved equality, since the two are
    not definitionally equal at this pin (see the header). -/
theorem BSD_G1_curve_eq : BSD_E143.baseChange BSD_K43 = E143K := by
  ext <;> simp [BSD_E143, E143K, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]

/-- The cast `AddEquiv` between point groups along an equality
    of curves over `BSD_K43` (by `subst` on the equality, the
    transport is the identity equivalence). -/
noncomputable def BSD_G1_castEquiv {W₁ W₂ : WeierstrassCurve BSD_K43}
    (h : W₁ = W₂) :
    WeierstrassCurve.Affine.Point W₁ ≃+ WeierstrassCurve.Affine.Point W₂ := by
  subst h
  exact AddEquiv.refl _

/-- **(b5), the point identification.** `E(K)` in the bridge's
    language (`BSD_E143Points BSD_K43`) is `E(K)` in
    TateLimit's language (`E143KPoints`), as an additive
    equivalence. -/
noncomputable def BSD_G1_pointEquiv : BSD_E143Points BSD_K43 ≃+ E143KPoints :=
  BSD_G1_castEquiv BSD_G1_curve_eq

/-- The Néron–Tate canonical height on the bridge's point
    group: TateLimit's `canonicalHeight` transported along
    `BSD_G1_pointEquiv`. -/
noncomputable def BSD_G1_canonicalHeight (P : BSD_E143Points BSD_K43) : ℝ :=
  canonicalHeight (BSD_G1_pointEquiv P)

/-- Nonnegativity of the transported height. -/
theorem BSD_G1_canonicalHeight_nonneg (P : BSD_E143Points BSD_K43) :
    0 ≤ BSD_G1_canonicalHeight P :=
  canonicalHeight_nonneg _

/-- The exact parallelogram identity for the transported
    height — so the descent machine's approximate law is fed
    with constant `C := 0`. -/
theorem BSD_G1_canonicalHeight_parallelogram (P Q : BSD_E143Points BSD_K43) :
    BSD_G1_canonicalHeight (P + Q) + BSD_G1_canonicalHeight (P - Q)
      = 2 * (BSD_G1_canonicalHeight P + BSD_G1_canonicalHeight Q) := by
  have e1 : BSD_G1_pointEquiv (P + Q)
      = BSD_G1_pointEquiv P + BSD_G1_pointEquiv Q :=
    BSD_G1_pointEquiv.map_add P Q
  have e2 : BSD_G1_pointEquiv (P - Q)
      = BSD_G1_pointEquiv P - BSD_G1_pointEquiv Q :=
    map_sub BSD_G1_pointEquiv P Q
  show canonicalHeight (BSD_G1_pointEquiv (P + Q))
      + canonicalHeight (BSD_G1_pointEquiv (P - Q))
      = 2 * (canonicalHeight (BSD_G1_pointEquiv P)
        + canonicalHeight (BSD_G1_pointEquiv Q))
  rw [e1, e2]
  exact canonicalHeight_parallelogram _ _

/-- **Northcott for TateLimit's canonical height**, packaged
    in this brick: if `ĥ(P) ≤ b` then the `n = 0` distance
    bound gives `P.naiveHeight ≤ b + naiveHeightDupBound / 3`,
    and the naive-height sublevel set is finite by Mathlib's
    `WeierstrassCurve.Affine.finite_naiveHeight_le`. -/
instance BSD_G1_northcott_native : Northcott canonicalHeight where
  finite_le b := by
    refine Set.Finite.subset
      (WeierstrassCurve.Affine.finite_naiveHeight_le E143K
        (b + naiveHeightDupBound / 3)) ?_
    intro P hP
    have hP' : canonicalHeight P ≤ b := hP
    have h0 : |P.naiveHeight - canonicalHeight P| ≤ naiveHeightDupBound / 3 := by
      have h := dist_tateSeq_canonicalHeight P 0
      rw [pow_zero, mul_one] at h
      have e : tateSeq P 0 = P.naiveHeight := by
        simp only [tateSeq, pow_zero, one_nsmul, div_one]
      rw [e, Real.dist_eq] at h
      exact h
    have h2 := (abs_le.mp h0).2
    show P.naiveHeight ≤ b + naiveHeightDupBound / 3
    linarith

/-- **Northcott for the transported height**, by preimage
    along the point equivalence. -/
instance BSD_G1_northcott : Northcott BSD_G1_canonicalHeight where
  finite_le b := by
    have h := Northcott.finite_le (h := canonicalHeight) b
    have hinj : Function.Injective BSD_G1_pointEquiv :=
      BSD_G1_pointEquiv.injective
    have hsub : {P : BSD_E143Points BSD_K43 | BSD_G1_canonicalHeight P ≤ b}
        ⊆ BSD_G1_pointEquiv ⁻¹' {Q : E143KPoints | canonicalHeight Q ≤ b} :=
      fun P hP => hP
    exact Set.Finite.subset (h.preimage hinj.injOn) hsub

/-- **G1-BRICK-1, the §2c assembly.** Weak Mordell–Weil for
    `E(K)` — the subgroup of doubles having finite index —
    implies finite generation of `E(K)`, by Mathlib's descent
    machine fed with the transported Néron–Tate height
    (nonnegative, exact parallelogram law with `C := 0`,
    Northcott by `BSD_G1_northcott`). The hypothesis is the
    §2a deliverable; it is consumed, not proved, here. -/
theorem BSD_G1_fg_of_finiteIndex
    (hFI : (nsmulAddMonoidHom (α := BSD_E143Points BSD_K43) 2).range.FiniteIndex) :
    AddGroup.FG (BSD_E143Points BSD_K43) := by
  haveI := BSD_G1_northcott
  refine AddCommGroup.fg_of_descent' (C := 0) hFI
    (fun P => BSD_G1_canonicalHeight_nonneg P) (fun P Q => ?_)
  have h := BSD_G1_canonicalHeight_parallelogram P Q
  rw [show BSD_G1_canonicalHeight (P + Q) + BSD_G1_canonicalHeight (P - Q)
        - 2 * (BSD_G1_canonicalHeight P + BSD_G1_canonicalHeight Q) = 0 by
      linarith [h]]
  simp

/-- **The (a)-form.** Finiteness of the quotient by the
    subgroup of doubles — the §2a deliverable's shape (the
    Dec-11 scoping's `⧸ (2 • ⊤)`; see the header note) —
    implies finite generation, via Mathlib's
    `FiniteIndex`-of-finite-quotient identification. -/
theorem BSD_G1_fg_of_finite_quotient
    (h : Finite (BSD_E143Points BSD_K43 ⧸
      (nsmulAddMonoidHom (α := BSD_E143Points BSD_K43) 2).range)) :
    AddGroup.FG (BSD_E143Points BSD_K43) :=
  BSD_G1_fg_of_finiteIndex AddSubgroup.finiteIndex_of_finite_quotient

/-- **The brick's composed deliverable.** Finiteness of
    `E(K)/2E(K)` (the §2a deliverable) implies finiteness of
    `BSD_H1_conj` — the finiteness input brick (iii) of
    bridge-K14 consumes — by the §2c assembly above and the
    ported MW3a reduction (`BSD_MW3a_finite_H1_conj`). All
    remaining G1 content is thereby converted into the one
    FiniteIndex input. -/
theorem BSD_G1_finite_H1_conj
    (h : Finite (BSD_E143Points BSD_K43 ⧸
      (nsmulAddMonoidHom (α := BSD_E143Points BSD_K43) 2).range)) :
    Finite BSD_H1_conj :=
  BSD_MW3a_finite_H1_conj (BSD_G1_fg_of_finite_quotient h)

/-- **H3 consumer-form socket — HERMITÉ-K(d, S) restricted to
    Galois intermediate fields.** Stated by David's fire
    (2026-12-28) as a named, UNPROVED socket; nothing in this
    brick or elsewhere cites it as discharged.

    The frozen HERMITÉ-K(d, S) (HERMITE-SCOPING-2026-12-11.md
    §1) quantifies over arbitrary intermediate fields `L` of
    the ambient closure of `K` with `K ⊆ L`, `[L : K] ≤ d`,
    unramified outside `S`. This consumer form restricts `L`
    to Galois intermediate fields (`[IsGalois K L]`) — the
    set the Selmer consumption actually ranges over, and the
    form under which the landed wild bound (c) assembles
    (STOPPED-H3-RECORD-2026-12-17). Ambient: `BSD_Kbar43`,
    the house's fixed algebraic closure of `K = BSD_K43`
    (HERMITE-SCOPING §1). Unramifiedness is in the scoping's
    ideal form: at every prime `𝔓` of `𝒪_L` above a prime
    `𝔭 ∉ S` of `K`, `Ideal.ramificationIdx 𝔓 𝒪_K = 1`.
    The frozen HERMITE-K itself is untouched by this
    statement. -/
def BSD_H3_hermite_galois_form : Prop :=
  ∀ (d : ℕ) (S : Finset (Ideal (NumberField.RingOfIntegers BSD_K43))),
    {L : {L : IntermediateField BSD_K43 BSD_Kbar43 // FiniteDimensional BSD_K43 L} |
      haveI : FiniteDimensional BSD_K43 L.1 := L.2
      haveI : NumberField L.1 :=
        @NumberField.mk _ _ inferInstance (FiniteDimensional.trans ℚ BSD_K43 L.1)
      Module.finrank BSD_K43 L.1 ≤ d ∧
      IsGalois BSD_K43 L.1 ∧
      ∀ (𝔭 : Ideal (NumberField.RingOfIntegers BSD_K43)),
        𝔭.IsPrime → 𝔭 ≠ ⊥ → 𝔭 ∉ S →
        ∀ (𝔓 : Ideal (NumberField.RingOfIntegers L.1)),
          𝔓.IsPrime → 𝔓 ≠ ⊥ →
          𝔓.under (NumberField.RingOfIntegers BSD_K43) = 𝔭 →
          Ideal.ramificationIdx 𝔓 (NumberField.RingOfIntegers BSD_K43) = 1}.Finite

end Towers.BSD
