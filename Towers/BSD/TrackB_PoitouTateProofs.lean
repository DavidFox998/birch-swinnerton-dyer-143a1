/-
PROOF MODULE — Track B, Stage 2B (FIRE STAGE 2B, David's word
2026-12-05). Proof layer for the Poitou–Tate statement files
TrackB_PoitouTate / TrackB_PoitouTateSublemmas. Scratch only;
not in Towers; nothing pushed.

CHAIN LISTING (per item: hypotheses consumed / not consumed;
the Stage 3 boundary (iii) deferral STANDS throughout — these
proofs consume the grounded Selmer/Sha vocabulary exactly as
the tree states it (`ShaSelmerExactSequence`, BSD_Stage0_
Grounded) and construct no genuine Selmer group, no genuine
Sha, and no genuine global duality; no closure of the
deferral is claimed anywhere in this module):

- (ii-s1) surjOnThreePrimary: CONSUMES the boundary sequence
  hypothesis — its third clause IS the surjectivity, with the
  comparison map g taken from the sequence package itself.
  The first two clauses of the sequence are not consumed.
- (ii-s2) finiteSource: CONSUMES the corank hypothesis
  (the AddEquiv to ZMod 3); finiteness transfers along the
  equivalence. The killed-by-3 hypothesis is part of the
  statement's signature and is not needed by this proof —
  recorded explicitly.
- (ii-s3) exactnessFromSteps: CONSUMES both step hypotheses:
  surjectivity gives, for each 3-primary element, a chosen
  preimage in Sel (classical choice on the existence clause);
  the resulting map from the 3-primary subtype to Sel is
  injective, and finiteness of Sel (the second step) transfers.
- (ii-a) PoitouTateExactness: proved by the (ii-s3) assembly
  applied to (ii-s1) and (ii-s2). Consumes exactly what the
  steps consume.
- (ii-b) PoitouTateGlobal: the local-pairing hypothesis is
  NOT consumed. The conclusion (ii-a) is proved outright by
  the assembly above. Recorded explicitly, per the fire's
  chain-listing discipline.
-/
import TrackB_PoitouTate
import TrackB_PoitouTateSublemmas

namespace Towers.BSD

/-- **(ii-s1) PROVED** — surjectivity onto the 3-primary part:
    the third clause of the boundary sequence, with the
    sequence's own comparison map. -/
theorem TB_PT_surjOnThreePrimary_143a1_proved :
    TB_PT_surjOnThreePrimary_143a1 := by
  intro Sha Sel _ _ hseq
  obtain ⟨_, g, -, -, hg⟩ := hseq
  exact ⟨g, hg⟩

/-- **(ii-s2) PROVED** — finite source: finiteness of `ZMod 3`
    transported along the given AddEquiv. The killed-by-3
    hypothesis is not consumed by this proof. -/
theorem TB_PT_finiteSource_143a1_proved
    (Sel : Type) [AddCommGroup Sel]
    (_h3 : ∀ x : Sel, 3 • x = 0)
    (hcor : Nonempty (Sel ≃+ ZMod 3)) :
    Finite Sel :=
  hcor.elim fun e => Finite.of_equiv (ZMod 3) e.symm.toEquiv

/-- **(ii-s3) PROVED** — assembly edge: surjectivity plus the
    finite-source step yield exactness. The 3-primary subtype
    injects into Sel by chosen preimages, so it is finite. -/
theorem TB_PT_exactnessFromSteps_143a1_proved :
    TB_PT_exactnessFromSteps_143a1 := by
  intro hsurj hfin Sha Sel _ _ hseq h3 hcor
  obtain ⟨g, hg⟩ := hsurj Sha Sel hseq
  have hfinSel : Finite Sel := hfin Sel h3 hcor
  let choose : {s : Sha // ∃ n : ℕ, (3 ^ n) • s = 0} → Sel :=
    fun s => Classical.choose (hg s.1 s.2)
  have hspec : ∀ s : {s : Sha // ∃ n : ℕ, (3 ^ n) • s = 0},
      g (choose s) = s.1 :=
    fun s => Classical.choose_spec (hg s.1 s.2)
  refine Finite.of_injective choose (fun a b hab => Subtype.ext ?_)
  have ha := hspec a
  have hb := hspec b
  rw [← ha, ← hb, hab]

/-- **(ii-a) PROVED** — Poitou–Tate exactness, boundary form,
    by the (ii-s3) assembly of (ii-s1) and (ii-s2). -/
theorem TB_PoitouTateExactness_143a1_proved :
    TB_PoitouTateExactness_143a1 :=
  TB_PT_exactnessFromSteps_143a1_proved
    TB_PT_surjOnThreePrimary_143a1_proved
    (fun Sel _ h3 hcor => TB_PT_finiteSource_143a1_proved Sel h3 hcor)

/-- **(ii-b) PROVED** — Poitou–Tate global duality edge. The
    local-pairing hypothesis is NOT consumed: the conclusion
    (ii-a) is proved outright by the assembly. Recorded per
    the fire's chain-listing discipline. -/
theorem TB_PoitouTateGlobal_143a1_proved : TB_PoitouTateGlobal_143a1 :=
  fun _ => TB_PoitouTateExactness_143a1_proved

end Towers.BSD
