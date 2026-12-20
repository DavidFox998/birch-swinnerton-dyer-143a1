/-
STATEMENT SCAFFOLDING — NOT A PROOF, NOT IN TOWERS.
Track B (Tate / Poitou–Tate) statement layer (iii), SECOND
LEVEL: sub-lemma split of the Selmer bound lemmas that Track
A's K11 consumes (TrackB_SelmerBound, (iii-b)/(iii-c)).
Idle-work NEXT-BATCH 2f, Box 2 scratch only. Statements only —
theorem shapes below carry `sorry` proofs BY DESIGN (statement
layer); nothing here is in the tree, is pushed, or is cited by
any gated file.

The split: K11 draws on Track B in three distinguishable ways,
and the sub-lemmas name each — the packaged-inputs form (s1:
(iii-c) with its two duality inputs pre-conjoined as the (iii-a)
package `TB_K11_TrackBInputs_143a1`, the single-hypothesis edge
K11's citation actually cites), the per-prime uniform form
(s2: the same bound quantified over a chosen Kolyvagin prime —
the shape the Chebotarev choice inside K11 consumes, one prime
at a time), and the unbundled form (s3: (iii-b) with the
boundary pair's data as explicit arguments in the order K11's
assembly applies them — exactness first, then the pair).
The corank-1 input itself remains K9 + Chebotarev (Track A);
no sub-lemma here states or proves it.
-/
import Towers.BSD.BSD_Stage0_Grounded
import Towers.BSD.BSD_Stage0_Sockets
import Towers.BSD.BSD_Stage0_ShaFiniteness
import TrackB_LocalTateDuality
import TrackB_PoitouTate
import TrackB_SelmerBound

namespace Towers.BSD

/-- **TB (iii-s1) — Selmer bound from the packaged Track B
    inputs**: the (iii-a) package (local pairing ∧ global
    duality, as one hypothesis) plus a boundary-form pair with
    Sel killed by 3 of 𝔽₃-corank 1 yields Ш[3^∞] finiteness.
    This is the single-hypothesis form of the edge K11 draws
    on Track B as a whole. STATEMENT ONLY — proof is `sorry`
    by design. -/
theorem TB_SelmerBound_fromPackage_143a1
    (hPkg : TB_K11_TrackBInputs_143a1)
    (Sha Sel : Type) [AddCommGroup Sha] [AddCommGroup Sel]
    (hseq : ShaSelmerExactSequence Sha Sel)
    (h3 : ∀ x : Sel, 3 • x = 0)
    (hcor : Nonempty (Sel ≃+ ZMod 3)) :
    Finite {s : Sha // ∃ n : ℕ, (3 ^ n) • s = 0} :=
  (hPkg.2 hPkg.1) Sha Sel hseq h3 hcor

/-- **TB (iii-s2) — Selmer bound, uniform in the chosen
    prime**: for every Kolyvagin prime ℓ, the (iii-b) bound
    holds. K11's proof chooses ℓ (Chebotarev) and then applies
    the bound at that ℓ; stating the bound with the prime
    quantified outside the duality hypotheses records that the
    Track B input does not depend on the choice. STATEMENT
    ONLY — proof is `sorry` by design. -/
theorem TB_SelmerBound_uniformInPrime_143a1
    (hPT : TB_PoitouTateExactness_143a1)
    (Sha Sel : Type) [AddCommGroup Sha] [AddCommGroup Sel]
    (hseq : ShaSelmerExactSequence Sha Sel)
    (h3 : ∀ x : Sel, 3 • x = 0)
    (hcor : Nonempty (Sel ≃+ ZMod 3)) :
    ∀ ℓ, IsKolyvaginPrime ℓ →
      Finite {s : Sha // ∃ n : ℕ, (3 ^ n) • s = 0} :=
  fun _ _ => hPT Sha Sel hseq h3 hcor

/-- **TB (iii-s3) — Selmer bound, unbundled**: (iii-b) with the
    hypotheses in assembly order — exactness, then the boundary
    pair and its two control facts — as a single named lemma,
    so Track A's discharge of K11 can cite the application
    shape directly instead of re-currying (iii-b) at the use
    site. STATEMENT ONLY — proof is `sorry` by design. -/
theorem TB_SelmerBound_unbundled_143a1
    (hPT : TB_PoitouTateExactness_143a1)
    (Sha Sel : Type) [AddCommGroup Sha] [AddCommGroup Sel]
    (hseq : ShaSelmerExactSequence Sha Sel)
    (h3 : ∀ x : Sel, 3 • x = 0)
    (hcor : Nonempty (Sel ≃+ ZMod 3)) :
    Finite {s : Sha // ∃ n : ℕ, (3 ^ n) • s = 0} :=
  hPT Sha Sel hseq h3 hcor

end Towers.BSD
