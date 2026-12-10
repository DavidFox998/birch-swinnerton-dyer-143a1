/-
PROOF MODULE — Track B, Stage 2B (FIRE STAGE 2B, David's word
2026-12-05). Proof layer for the Selmer bound statement files
TrackB_SelmerBound / TrackB_SelmerBoundSublemmas — the lemmas
Track A's K11 consumes from Track B. Scratch only; not in
Towers; nothing pushed.

CHAIN LISTING (per item: hypotheses consumed / not consumed;
the Stage 3 boundary (iii) deferral STANDS throughout — every
proof below routes through the boundary-form exactness
statement (ii-a) and consumes the grounded Selmer/Sha
vocabulary as-is; no genuine Selmer group, Sha, or duality
object is constructed; no closure of the deferral is claimed
anywhere in this module):

- (iii-a) K11_TrackBInputs: the package name, delivered by
  elaboration — proved as the conjunction of the (i-b) and
  (ii-b) proof terms. Consumes: both component proofs.
- (iii-b) SelmerBound_Sha3Finite: CONSUMES the exactness
  hypothesis (ii-a) and the boundary pair data (sequence,
  killed-by-3, corank) — it is the application of (ii-a).
- (iii-c) SelmerBound_FromDuality: CONSUMES both duality
  hypotheses: global duality (ii-b) applied to the local
  pairing (i-b) yields exactness, then (iii-b).
- (iii-s1) fromPackage: CONSUMES the (iii-a) package —
  destructured into its two components, then (iii-c).
- (iii-s2) uniformInPrime: CONSUMES the exactness hypothesis
  and the boundary data via (iii-b); the prime argument and
  its Kolyvagin hypothesis are NOT consumed — the bound does
  not depend on the chosen prime. Recorded explicitly.
- (iii-s3) unbundled: CONSUMES exactly what (iii-b) consumes;
  it is (iii-b) restated in assembly order.
-/
import TrackB_SelmerBound
import TrackB_SelmerBoundSublemmas
import TrackB_LocalTateProofs
import TrackB_PoitouTateProofs

namespace Towers.BSD

/-- **(iii-a) PROVED** — the Track B input package for K11:
    the local pairing and the global duality edge, as proved
    in the companion proof modules. -/
theorem TB_K11_TrackBInputs_143a1_proved : TB_K11_TrackBInputs_143a1 :=
  ⟨TB_LocalTatePairing_143a1_proved, TB_PoitouTateGlobal_143a1_proved⟩

/-- **(iii-b) PROVED** — Selmer bound: Sha[3^∞] finiteness from
    Poitou–Tate exactness, by direct application of (ii-a). -/
theorem TB_SelmerBound_Sha3Finite_143a1_proved
    (hPT : TB_PoitouTateExactness_143a1)
    (Sha Sel : Type) [AddCommGroup Sha] [AddCommGroup Sel]
    (hseq : ShaSelmerExactSequence Sha Sel)
    (h3 : ∀ x : Sel, 3 • x = 0)
    (hcor : Nonempty (Sel ≃+ ZMod 3)) :
    Finite {s : Sha // ∃ n : ℕ, (3 ^ n) • s = 0} :=
  hPT Sha Sel hseq h3 hcor

/-- **(iii-c) PROVED** — Selmer bound composed from the duality
    package: (ii-b) applied to (i-b) gives exactness; (iii-b)
    finishes. -/
theorem TB_SelmerBound_FromDuality_143a1_proved
    (hLoc : TB_LocalTatePairing_143a1)
    (hPT : TB_PoitouTateGlobal_143a1)
    (Sha Sel : Type) [AddCommGroup Sha] [AddCommGroup Sel]
    (hseq : ShaSelmerExactSequence Sha Sel)
    (h3 : ∀ x : Sel, 3 • x = 0)
    (hcor : Nonempty (Sel ≃+ ZMod 3)) :
    Finite {s : Sha // ∃ n : ℕ, (3 ^ n) • s = 0} :=
  TB_SelmerBound_Sha3Finite_143a1_proved (hPT hLoc) Sha Sel hseq h3 hcor

/-- **(iii-s1) PROVED** — Selmer bound from the packaged Track B
    inputs: the package is destructured, then (iii-c). -/
theorem TB_SelmerBound_fromPackage_143a1_proved
    (hPkg : TB_K11_TrackBInputs_143a1)
    (Sha Sel : Type) [AddCommGroup Sha] [AddCommGroup Sel]
    (hseq : ShaSelmerExactSequence Sha Sel)
    (h3 : ∀ x : Sel, 3 • x = 0)
    (hcor : Nonempty (Sel ≃+ ZMod 3)) :
    Finite {s : Sha // ∃ n : ℕ, (3 ^ n) • s = 0} :=
  TB_SelmerBound_FromDuality_143a1_proved hPkg.1 hPkg.2 Sha Sel hseq h3 hcor

/-- **(iii-s2) PROVED** — Selmer bound, uniform in the chosen
    prime: the prime and its Kolyvagin hypothesis are NOT
    consumed; the bound is (iii-b) at every prime. -/
theorem TB_SelmerBound_uniformInPrime_143a1_proved
    (hPT : TB_PoitouTateExactness_143a1)
    (Sha Sel : Type) [AddCommGroup Sha] [AddCommGroup Sel]
    (hseq : ShaSelmerExactSequence Sha Sel)
    (h3 : ∀ x : Sel, 3 • x = 0)
    (hcor : Nonempty (Sel ≃+ ZMod 3)) :
    ∀ ℓ, IsKolyvaginPrime ℓ →
      Finite {s : Sha // ∃ n : ℕ, (3 ^ n) • s = 0} :=
  fun _ _ => TB_SelmerBound_Sha3Finite_143a1_proved hPT Sha Sel hseq h3 hcor

/-- **(iii-s3) PROVED** — Selmer bound, unbundled: (iii-b) in
    assembly order, as a direct application of (ii-a). -/
theorem TB_SelmerBound_unbundled_143a1_proved
    (hPT : TB_PoitouTateExactness_143a1)
    (Sha Sel : Type) [AddCommGroup Sha] [AddCommGroup Sel]
    (hseq : ShaSelmerExactSequence Sha Sel)
    (h3 : ∀ x : Sel, 3 • x = 0)
    (hcor : Nonempty (Sel ≃+ ZMod 3)) :
    Finite {s : Sha // ∃ n : ℕ, (3 ^ n) • s = 0} :=
  hPT Sha Sel hseq h3 hcor

end Towers.BSD
