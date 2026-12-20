/-
STATEMENT SCAFFOLDING — NOT A PROOF, NOT IN TOWERS.
Track B (Tate / Poitou–Tate) statement layer (ii), SECOND LEVEL:
sub-lemma split of Poitou–Tate exactness (TrackB_PoitouTate,
(ii-a) `TB_PoitouTateExactness_143a1`). Idle-work NEXT-BATCH 2f,
Box 2 scratch only. Statements only; nothing here is in the tree,
is pushed, or is cited by any gated file.

The split: (ii-a)'s implication (boundary exact sequence + Sel
killed by 3 + Sel ≃+ ZMod 3 ⟹ Ш[3^∞] finite) decomposes into —
the surjectivity step (s1: every 3-primary element of Sha is hit
from Sel — the third clause of the boundary sequence, named as
the step the dimension count actually uses), the finite-source
step (s2: a group killed by 3 and AddEquiv to ZMod 3 is finite),
and the assembly edge (s3: the two steps, as hypotheses, yield
(ii-a)). Vocabulary is the tree's own §0.2(iii) boundary form
throughout; s1 deliberately does NOT unfold
`ShaSelmerExactSequence` — it restates the one clause as a
standalone ∃ over the comparison map, in the same shape.
-/
import Towers.BSD.BSD_Stage0_Grounded
import Towers.BSD.BSD_Stage0_Sockets
import Towers.BSD.BSD_Stage0_ShaFiniteness
import TrackB_LocalTateDuality
import TrackB_PoitouTate

namespace Towers.BSD

/-- **TB (ii-s1) — Surjectivity onto the 3-primary part**: for
    any boundary-form pair, there is a comparison map from Sel
    whose image covers every 3-primary torsion element of Sha.
    This is the exactness output of Poitou–Tate in boundary
    form — global duality is what puts the 3-primary part of Ш
    under Selmer control. STATEMENT ONLY. -/
def TB_PT_surjOnThreePrimary_143a1 : Prop :=
  ∀ (Sha Sel : Type) [AddCommGroup Sha] [AddCommGroup Sel],
    ShaSelmerExactSequence Sha Sel →
    ∃ g : Sel →+ Sha,
      ∀ s : Sha, (∃ n : ℕ, (3 ^ n) • s = 0) → ∃ x : Sel, g x = s

/-- **TB (ii-s2) — Finite source**: a group killed by 3 that is
    AddEquiv to ZMod 3 is finite. The elementary half of the
    dimension count — Selmer corank 1 in boundary form means
    Sel is a one-dimensional 𝔽₃-space, hence a finite source
    for the surjection of (ii-s1). STATEMENT ONLY — proof is
    `sorry` by design (statement layer). -/
theorem TB_PT_finiteSource_143a1
    (Sel : Type) [AddCommGroup Sel]
    (h3 : ∀ x : Sel, 3 • x = 0)
    (hcor : Nonempty (Sel ≃+ ZMod 3)) :
    Finite Sel :=
  hcor.elim fun e => Finite.of_equiv (ZMod 3) e.symm.toEquiv

/-- **TB (ii-s3) — Assembly edge**: surjectivity onto the
    3-primary part (ii-s1), together with the finite-source
    step (ii-s2, as the implication it is used in), yields the
    exactness consequence (ii-a). Stated as an implication over
    the two step-names so the registry records the split's
    assembly exactly. STATEMENT ONLY. -/
def TB_PT_exactnessFromSteps_143a1 : Prop :=
  TB_PT_surjOnThreePrimary_143a1 →
  (∀ (Sel : Type) [AddCommGroup Sel],
    (∀ x : Sel, 3 • x = 0) → Nonempty (Sel ≃+ ZMod 3) →
    Finite Sel) →
  TB_PoitouTateExactness_143a1

end Towers.BSD
