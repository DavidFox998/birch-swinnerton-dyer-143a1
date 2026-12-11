# L12 final report — ADDENDUM / correction entry (2026-11-29)

Correction entry appended per David's ruling 2026-11-29 07:39.
L12-FINAL-REPORT.md stands unedited: G2 PASS, G3 PASS, containment
FAIL as computed, cause = stage-0 PARI `ellperiods` area.

## Stage 3 rerun (this correction is not the plan's one refinement)

Identical inputs to stage 3 except the period area: house area
area(Λ) = Ω²·Im(τ_E) from the certified Ω interval and Step 3's
τ_E = 0.5 + 1.023274592696461205599566329224212815833j:
area ∈ [3.970916595296380987232379178422603399…, 
        3.970916595296380987232379339684389308…].
κ, the AFE L(Sym²f, 2) hull, D1/D2/D3, G0/G1′/G2/G3 unchanged.

- Π rerun interval:
  [2.7259119446953084107124325386626964852383488924206000074060356379662771262419021,
   2.7259119446953084107132434852133189470132910489671084544063725873808532713492144]
  width 8.109e-22.
- Certified interval:
  [2.725911944695308410712432592358765226236862917219863922441993081149655648657995763813,
   2.725911944695308410713243403915213276511261847224622619123894195511611695559739553885]
  width 8.108e-22.
- Π rerun center 2.725911944695308410712838011938007716126;
  certified center 2.725911944695308410712837998136989251374;
  **distance from certified center: 1.38e-26.**

## Verdict (rerun): INCONCLUSIVE — overlap-only

The rerun interval overlaps the certified interval almost entirely
but is not contained: it extends 5.4e-26 below the certified lower
edge and 8.1e-26 above the certified upper edge. The rerun enclosure
is 1.35e-25 wider than the certified enclosure — both widths are
dominated by the certified C interval (2.93e-22, relative 2.97e-22);
the push-through route adds ~1e-25 of enclosure width (Ω interval,
L hull) on top, so strict containment through this route is
arithmetically out of reach regardless of center agreement.
The centers agree to 1.38e-26: the value is settled; only the
enclosure comparison is not.

Per the plan, INCONCLUSIVE permits exactly one refinement. This
rerun was the correction, not the refinement (David's ruling), so
the refinement remains available on David's word. No balance-sheet
entry changes; none has been made.
