import Towers.BSD.BSD_Stage0_Grounded

/-!
# BSD_Stage0_ShaFiniteness — addendum C0: the JSP-001043 statement

The general statement module for JSP-001043 (finiteness of
Tate–Shafarevich groups), per the ADOPTED addendum
(GZ-KOLYVAGIN-PLAN-ADDENDUM-JSP001043-CATCHUP-2026-12-03, piece
C0). Design rule of the addendum: IMPORT, NEVER RESTATE — this
module imports the Stage 0 grounded layer and introduces no
second definition of any BSD socket.

## Fidelity to MathDB #355259

The published statement: Ш(E/K) is finite for **every** number
field K and **every** elliptic curve E/K. `ShaFiniteness` below
quantifies over exactly that: all number fields, all
Weierstrass curves over them. The statement is not narrowed to
the programme's curves.

## Named limitation (the §0.2(iii) boundary, again)

Ш as a genuine cohomological object does not exist in Mathlib
v4.12.0, for general E/K any more than for 143a1 (grounding is
deferred to Stage 3, on the record in BSD_Stage0_Grounded). The
statement therefore carries Ш in the same boundary form as the
programme's own sockets: an abstract AddCommGroup tied to E(K)
by the defining exact sequence
0 → E(K)/3E(K) → Sel⁽³⁾(E/K) → Ш(E/K)[3^∞] → 0
(`ShaExactSequencePropertyGeneral`), asserted finite. When
Stage 3 grounds Ш, this module's statement is re-pointed at the
genuine object; until then the boundary form is the statement,
and this paragraph is its limitation record — the quantifier
shape is the conjecture's, the Sha object is the boundary form's.
The prime in the exact sequence is the programme's prime 3; the
finiteness assertion itself is prime-independent (Ш finite iff
its boundary-form witness is finite, given the sequence).
-/

namespace Towers.BSD

/-- **The defining exact sequence, general form**: for a
    Weierstrass curve `E` over a number field `K`, an abstract
    AddCommGroup `Sha` satisfies the Selmer/Sha exact-sequence
    property (boundary form, §0.2(iii)) if there is a Selmer-side
    group `Sel` and maps `f : E(K) →+ Sel`, `g : Sel →+ Sha`
    with ker f = 3E(K), ker g = im f, and every 3-primary
    torsion element of `Sha` in the image of `g`. This is the
    general-(K, E) form of `ShaSelmerExactSequence`; it is a
    property, not a definition of Ш. -/
def ShaExactSequencePropertyGeneral (K : Type) [Field K] [NumberField K]
    [DecidableEq K] (E : WeierstrassCurve.Affine K) (Sha : Type)
    [AddCommGroup Sha] : Prop :=
  ∃ (Sel : Type) (_ : AddCommGroup Sel)
    (f : WeierstrassCurve.Affine.Point E →+ Sel) (g : Sel →+ Sha),
    (∀ x : WeierstrassCurve.Affine.Point E, f x = 0 ↔
      ∃ z : WeierstrassCurve.Affine.Point E, 3 • z = x) ∧
    (∀ x : Sel, g x = 0 ↔ ∃ y : WeierstrassCurve.Affine.Point E, f y = x) ∧
    (∀ s : Sha, (∃ n : ℕ, (3 ^ n) • s = 0) → ∃ x : Sel, g x = s)

/-- **ShaFiniteness — JSP-001043, the Tate–Shafarevich
    finiteness statement** (MathDB #355259): for every number
    field K and every elliptic curve E/K, Ш(E/K) — in the
    boundary form of the header — is finite. A statement only:
    nothing in Stage 0 proves it, for any curve, and the
    program's per-curve records live in the BSD balance sheet
    and the JSP-001043 ledger, not here. -/
def ShaFiniteness : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K),
    ∃ (Sha : Type) (_ : AddCommGroup Sha),
      ShaExactSequencePropertyGeneral K E Sha ∧ Finite Sha

/-- **Specialization to 143a1** (the C0 wiring, proved): the
    general statement, instantiated at (K43, E143K), yields
    exactly the Sha half of the grounded K12 companion — the
    boundary-form Sha for 143a1 over K, with its exact sequence
    against the grounded E(K), and finite. This is the formal
    sense in which the JSP-001043 statement and the BSD
    programme's grounded layer are one statement layer, not
    two: the general property at (K43, E143K) IS
    `ShaSelmerExactSequence` by construction. -/
theorem ShaFiniteness.sha_half_143a1 (h : ShaFiniteness) :
    ∃ (Sha Sel : Type) (_ : AddCommGroup Sha) (_ : AddCommGroup Sel),
      ShaSelmerExactSequence Sha Sel ∧ Finite Sha := by
  obtain ⟨Sha, iSha, ⟨Sel, iSel, f, g, h1, h2, h3⟩, hfin⟩ := h K43 E143K
  exact ⟨Sha, Sel, iSha, iSel, ⟨f, g, h1, h2, h3⟩, hfin⟩

end Towers.BSD
