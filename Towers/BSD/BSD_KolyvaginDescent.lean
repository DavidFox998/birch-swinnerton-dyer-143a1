import Towers.BSD.B03_LFunction

/-!
# BSD_KolyvaginDescent — Kolyvagin Step 1: the descent K13 + K14

Staged by KOLYVAGIN-BRIEF-2026-11-28; fired by David 2026-11-28.
Scratch build first; nothing here is in the tree until sign-off.

## What this module is

The in-house half of the Kolyvagin deduction for 143a1, made
machine-checked: the DESCENT from K = ℚ(√−43) to ℚ.

Kolyvagin's theorem as cited (draft ledger K9–K12, in
calculator/cm-finder/KOLYVAGIN-PROOF-DRAFT.md) concludes at K.
The draft then descends to ℚ on paper: K13 (rank) is tagged
DEDUCED in-house, K14 (Sha finiteness) CITED-standard. This
module proves both descents in Lean, from ONE named hypothesis —
the K12 socket below — plus the descent's own structural inputs,
each named explicitly where it is used.

## What this module is NOT

- NOT K9–K11. The Euler system, local reciprocity, and the
  Poitou–Tate Selmer bound are not attempted here; they remain
  cited, and discharging them is what will one day prove the
  socket `BSD_KolyvaginConclusion_K`.
- NOT a proof of Gross–Zagier (the L12 front is separate).
- NOT a balance-sheet change. Row 13 stays CONDITIONAL until
  the socket is discharged in-house AND L12 closes.

## The K-side anchors

Mathlib v4.12.0 has no Mordell-Weil rank API and no
Tate–Shafarevich group for a base-changed curve, and the tree's
existing vocabulary (BSD_Rank, BSD_ShaCard) is ℚ-side only. The
K-side objects are therefore introduced as OPAQUE anchors — no
value is assigned to any of them, and no proof in this module
uses a value for them. Their content is exactly what the socket
asserts. This is the B01 pre-genesis-751 pattern (opaque anchors
for quantities Mathlib cannot yet express), kept opaque here on
purpose: defining them by fiat would bake the conclusion in.

## Honesty notes on the ℚ-side anchors

`BSD_Rank 143` and `BSD_ShaCard 143` are B01 definitional
anchors (LMFDB values, `= 1` by `rfl`). Two consequences, stated
plainly:

- In K13's corollary form (`BSD_KolyvaginDescent_K13_of_K12`),
  the descent inputs h_mono / h_lb are discharged against that
  anchor. The corollary is the fired spec's shape — K12 as the
  one hypothesis — but its ease is the anchor's, not the
  argument's. The primary theorem `BSD_KolyvaginDescent_K13`
  keeps h_mono / h_lb explicit: they are the real mathematical
  inputs (Heegner lower bound; rank monotonicity under base
  change), and against a genuine rank API they are the proof
  obligations.
- K14's conclusion is stated for the type-level Sha over ℚ
  (`Finite BSD_Sha_143_overQ`). The tree's card-based surface
  `BSD_Sha_OPEN 143` is B03's anchor encoding of the same claim;
  no bridge between the two encodings is asserted here.

BSD: OPEN (Clay). Classical trio. No Clay claim.
-/

namespace Towers.BSD

-- ============================================================
-- §1. K-side anchors (opaque — no values assigned)
-- ============================================================

/-- **Rank of E(K)**, K = ℚ(√−43), as an uninterpreted anchor.
    The Mordell-Weil rank of 143a1 base-changed to K. No value is
    assigned; `BSD_KolyvaginConclusion_K` asserts its value, and
    K9–K11 are the machinery that would one day prove that
    assertion. -/
opaque BSD_Rank_143_overK : ℕ

/-- **Ш(E/K) as an uninterpreted type** — the Tate–Shafarevich
    group of 143a1 over K, carried as a bare type because Mathlib
    v4.12.0 has no such group object. Finiteness of this type is
    the second half of the K12 socket. -/
opaque BSD_Sha_143_overK : Type

/-- **Ш(E/ℚ) as an uninterpreted type** — the type-level encoding
    of the Tate–Shafarevich group over ℚ, for K14's conclusion.
    (The tree's ℚ-side surface `BSD_Sha_OPEN 143` is the B03
    card-anchor encoding of the same finiteness claim.) -/
opaque BSD_Sha_143_overQ : Type

-- ============================================================
-- §2. The K12 socket
-- ============================================================

/-- **BSD_KolyvaginConclusion_K — THE K12 SOCKET.**

    Content, verbatim from the brief (KOLYVAGIN-BRIEF-2026-11-28)
    and the proof draft's ledger row K12:

        rank E(K) = 1  and  |Ш(E/K)| < ∞, in full,

    where K = ℚ(√−43). This is Kolyvagin's theorem's conclusion
    at K, stated as ONE named hypothesis. K9 (Euler system),
    K10 (local reciprocity), K11 (Selmer bound) remain CITED;
    discharging this socket in-house is their job, in a later
    step. Nothing in this module proves it. -/
def BSD_KolyvaginConclusion_K : Prop :=
  BSD_Rank_143_overK = 1 ∧ Finite BSD_Sha_143_overK

-- ============================================================
-- §3. K13 — rank descent
-- ============================================================

/-- **General rank descent** (any ranks, any extension):
    if the rank over the extension is 1, the rank below is at
    most the rank above (monotonicity), and the rank below is
    at least 1 (a non-torsion point below), then the rank below
    is exactly 1. Pure arithmetic — the elementary core of K13,
    reusable for any curve the calculator runs. -/
theorem BSD_rank_descent_general {rQ rK : ℕ}
    (hK : rK = 1) (h_mono : rQ ≤ rK) (h_lb : 1 ≤ rQ) :
    rQ = 1 :=
  le_antisymm (hK ▸ h_mono) h_lb

/-- **K13 — rank descent for 143a1** (draft ledger: DEDUCED
    in-house, here machine-checked).

    From the K12 socket plus the descent's two structural inputs:
      h_mono : rank E(ℚ) ≤ rank E(K) — rank monotonicity under
               base change (E(ℚ) is a subgroup of E(K); torsion-
               free rank is monotone on subgroups). Stated as an
               input: Mathlib v4.12.0 has no Mordell-Weil rank
               API against which to prove it here.
      h_lb   : 1 ≤ rank E(ℚ) — the Heegner lower bound: y_K =
               (2, 0) ∈ E(ℚ) is non-torsion (calculator Steps
               3–4: exact trace; ĥ(y_K) ≠ 0 certified), so the
               rank below is at least 1.
    Conclusion: `BSD_Rank 143 = 1`, the tree's ℚ-side rank
    surface. -/
theorem BSD_KolyvaginDescent_K13
    (hK12 : BSD_KolyvaginConclusion_K)
    (h_mono : BSD_Rank 143 ≤ BSD_Rank_143_overK)
    (h_lb : 1 ≤ BSD_Rank 143) :
    BSD_Rank 143 = 1 :=
  BSD_rank_descent_general hK12.1 h_mono h_lb

/-- **K13, socket-only form**: the descent inputs discharged
    against the B01 anchor (`BSD_Rank 143 = 1` by definition,
    LMFDB-anchored). This is the fired spec's one-hypothesis
    shape; its ease is the anchor's, disclosed in the header.
    The primary form above keeps the inputs explicit. -/
theorem BSD_KolyvaginDescent_K13_of_K12
    (hK12 : BSD_KolyvaginConclusion_K) :
    BSD_Rank 143 = 1 := by
  apply BSD_KolyvaginDescent_K13 hK12
  · rw [hK12.1]; exact le_of_eq rfl
  · exact le_of_eq rfl.symm

-- ============================================================
-- §4. K14 — Sha finiteness descent
-- ============================================================

/-- **General Sha descent** (any curve, any finite extension):
    if Ш over the extension is finite, and the restriction map
    Ш(ℚ) → Ш(K) has finite fibers controlled by a finite type ι
    (the pair (res, g) is injective — g records the kernel
    coordinate, classically H¹(Gal(K/ℚ), E(K))), then Ш over ℚ
    is finite. Proof: a finite type's product with a finite type
    is finite, and an injective map into a finite type makes
    the source finite. -/
theorem BSD_sha_descent_general {S_Q S_K ι : Type}
    [Finite S_K] [Finite ι]
    (res : S_Q → S_K) (g : S_Q → ι)
    (hinj : Function.Injective (fun x => (res x, g x))) :
    Finite S_Q :=
  Finite.of_injective _ hinj

/-- **K14 — Sha finiteness descent for 143a1** (draft ledger:
    CITED-standard, here machine-checked as a deduction).

    From the K12 socket's Sha half plus the restriction data:
      res  : Ш(E/ℚ) → Ш(E/K), the restriction map;
      ι, g : the finite kernel coordinate — classically the
             kernel of res lies in H¹(Gal(K/ℚ), E(K)), finite
             because E(K) is finitely generated; ι is that
             finite type and g the kernel-coordinate map;
      hinj : (res, g) jointly injective — a Sha class over ℚ is
             determined by its restriction and its kernel
             coordinate.
    Conclusion: `Finite BSD_Sha_143_overQ` — |Ш(E/ℚ)| < ∞ at
    the type level. Finiteness only; no value, matching the
    drafted statement's (b). -/
theorem BSD_KolyvaginDescent_K14
    (hK12 : BSD_KolyvaginConclusion_K)
    (ι : Type) [Finite ι]
    (res : BSD_Sha_143_overQ → BSD_Sha_143_overK)
    (g : BSD_Sha_143_overQ → ι)
    (hinj : Function.Injective (fun x => (res x, g x))) :
    Finite BSD_Sha_143_overQ := by
  haveI := hK12.2
  exact BSD_sha_descent_general res g hinj

end Towers.BSD
