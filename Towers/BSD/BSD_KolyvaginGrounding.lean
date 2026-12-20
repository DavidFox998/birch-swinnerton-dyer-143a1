import Towers.BSD.BSD_KolyvaginDescent
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# BSD_KolyvaginGrounding — the grounded K12 model (formalize port)

This module is the formalize-tree port of the build-head module
`Towers/BSD/BSD_KolyvaginGrounding.lean` (build-head
ef69f99fff9e6962920dd74aa240be39df0ab5ad, pin v4.12.0),
re-gated at this tree's pin v4.36.0. It is ported in eight
fires (APORT-1…APORT-8) per SCOPING-A-PORT-2026-12-19
(referee-audit-2026-12-19/): one grounding, not forked — the
same model the build-head ℚ-side statements are about.

APORT-1 (this landing) carries: the imports verbatim, §1
complete (the field K = ℚ(√−43) and the curve 143a1), and
the §2 fragment (`BSD_groundedRank` only). Later fires
append, in dependency order: the K-side model (§§5–9), the
ℚ-side instance (§10, where `BSD_Sha_Q` lands), the
restriction between closures (§11), the kernel coordinate
(§12), and the grounded K14 bridge (§13).

Excluded from the port, per the scoping: §§3–4 (the
rank-descent bridge: `h_mono` and `BSD_K13_grounded`), the
§2 tail (`BSD_KolyvaginConclusion_K_grounded`, the rank-half
socket def alone), `BSD_galoisAction_one`, and
`BSD_K13_grounded_full`.

The grounded socket stays a socket: Sha finiteness here is
CONDITIONAL at `BSD_KolyvaginConclusion_K_grounded_full`.
Grounding corrects the statement's home, not its truth.

BSD: OPEN (Clay). Classical trio. No Clay claim.
-/

namespace Towers.BSD

open Polynomial WeierstrassCurve

-- ============================================================
-- §1. The field K = ℚ(√−43) and the curve 143a1
-- ============================================================

/-- X² + 43 is irreducible over ℚ.
    Any monic degree-1 divisor supplies a rational root r
    with r² = −43, impossible. (Proof pattern: this tree's
    `X_sq_add_143_irred_BSD` in `BSD_NumberField.lean`.) -/
theorem X_sq_add_43_irred_BSD : Irreducible (X ^ 2 + C (43 : ℚ)) := by
  have hmonic : (X ^ 2 + C (43 : ℚ)).Monic :=
    monic_X_pow_add (degree_C_le.trans_lt (by decide))
  have hne1 : X ^ 2 + C (43 : ℚ) ≠ 1 := by
    intro h
    have h2 := congr_arg (AddMonoidAlgebra.coeff · 2) h
    simp only [coeff_add, coeff_X_pow, coeff_C, coeff_one, if_true, if_false] at h2
    norm_num at h2
  rw [hmonic.irreducible_iff_lt_natDegree_lt hne1]
  intro q hqm hqdeg hqdvd
  have hnd2 : (X ^ 2 + C (43 : ℚ)).natDegree = 2 := by compute_degree!
  have hq1 : q.natDegree = 1 := by
    simp only [hnd2, show (2 : ℕ) / 2 = 1 from rfl, Finset.mem_Ioc] at hqdeg
    omega
  have hqdeg1 : q.degree = 1 := by
    rw [degree_eq_natDegree hqm.ne_zero, hq1]; norm_cast
  obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one hqdeg1
  have hroot : IsRoot (X ^ 2 + C (43 : ℚ)) r :=
    dvd_iff_isRoot.mp (dvd_trans (dvd_iff_isRoot.mpr hr) hqdvd)
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hroot
  linarith [sq_nonneg r]

instance : Fact (Irreducible (X ^ 2 + C (43 : ℚ))) := ⟨X_sq_add_43_irred_BSD⟩

/-- **K = ℚ(√−43)**, as `AdjoinRoot (X² + 43)`. An `abbrev`,
    so the field and number-field instances for `AdjoinRoot`
    are inherited transparently (the pattern of this tree's
    `BSD_NumberField.lean`). -/
noncomputable abbrev BSD_K43 : Type := AdjoinRoot (X ^ 2 + C (43 : ℚ))

/-- **The curve 143a1**: the Weierstrass model
    `[0, −1, 1, −1, −2]` over ℚ (Δ = −1859, conductor 143) —
    the tree's model for 143a1, verified against PARI. -/
def BSD_E143 : WeierstrassCurve ℚ := ⟨0, -1, 1, -1, -2⟩

/-- The nonsingular `F`-rational points of 143a1 base-changed
    to `F` — the Mordell–Weil group E(F) at this pin, with
    Mathlib's `WeierstrassCurve.Affine.Point` group law. -/
abbrev BSD_E143Points (F : Type) [Field F] [Algebra ℚ F] : Type :=
  WeierstrassCurve.Affine.Point (BSD_E143.baseChange F)

-- ============================================================
-- §2. G1 — the grounded rank; the grounded socket (rank half)
-- ============================================================

/-- **G1 — the grounded Mordell–Weil rank**: the torsion-free
    rank of E(F), defined as the ℤ-module rank of the point
    group read as a natural number. No finite-generation
    hypothesis is used or needed: `Module.rank ℤ` is defined
    for every abelian group, and torsion contributes 0 to it. -/
noncomputable def BSD_groundedRank (F : Type) [Field F] [Algebra ℚ F] : ℕ :=
  by classical exact Cardinal.toNat (Module.rank ℤ (BSD_E143Points F))

