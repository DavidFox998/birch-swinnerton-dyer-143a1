import Towers.BSD.BSD_SchaeferACoreRows

/-!
# (d) BUILD, Module A — `BSD_SchaeferBplusBetaCriteria`

The signed criteria at general `(δ, NormSq)`
(DESIGN-D3-RECORD-2026-12-26 §3–§4, component A):

* (A1) the ν-leg forms as class statements at 11 and 13,
  generalizing ACoreRows' landed ν-par statements;
* (A2) the signed criteria: rows of a general class as the
  explicit function of `(δ_𝔮(x), NormSq(x))`, via the
  §FIRE2 item (3) root transport;
* (A3) the defect-explicit kernel identity (consumer
  shape = DESIGN-D1 §1).

This first landing is the **rational-class embedding**
`BSD_ratClassOf_Q` and its norm API: the ν-leg forms are
statements about `NormSq` read back through this
embedding, and no such embedding was landed before
(D1's "ratClass" was design-level only).  It is defined
by `QuotientGroup.lift` — squares map to squares — and
`NormSq` is a section of it on rational classes, since
`N_{L/ℚ}(q) = q³ = q · q²` for `q ∈ ℚˣ`.
-/

namespace Towers.BSD

/-- **The rational-class embedding**: the square class
    in `L` of a rational square class, by
    `QuotientGroup.lift` of `Units.map (algebraMap ℚ L)`;
    well-defined since squares map to squares. -/
noncomputable def BSD_ratClassOf_Q :
    BSD_SchaeferSqClassesRat_Q →* BSD_SchaeferSqClasses_Q :=
  QuotientGroup.lift BSD_SchaeferSqSubRat_Q
    ((QuotientGroup.mk' BSD_SchaeferSqSub_Q).comp
      (Units.map
        (algebraMap ℚ BSD_SchaeferL_Q).toMonoidHom))
    (by
      intro u hu
      have hu2 : ((QuotientGroup.mk'
            BSD_SchaeferSqSub_Q).comp
          (Units.map
            (algebraMap ℚ BSD_SchaeferL_Q).toMonoidHom)) u
          = 1 := by
        rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff,
          BSD_SchaeferSqSub_mem_Q]
        obtain ⟨v, hv⟩ :=
          (BSD_SchaeferSqSubRat_mem_Q u).mp hu
        exact ⟨Units.map
            (algebraMap ℚ BSD_SchaeferL_Q).toMonoidHom v,
          by rw [← map_mul, hv]⟩
      exact hu2)

/-- The embedding on a representative's class is the
    class of the embedded unit. -/
theorem BSD_ratClassOf_mk_Q (q : ℚˣ) :
    BSD_ratClassOf_Q (QuotientGroup.mk q)
      = BSD_SchaeferClassOf_Q
          (Units.map
            (algebraMap ℚ BSD_SchaeferL_Q).toMonoidHom
            q) :=
  QuotientGroup.lift_mk _ _ q

/-- The unit norm of an embedded rational is the cube:
    `N_{L/ℚ}(q) = q³`, by the landed norm formula at
    `elt(q, 0, 0)`. -/
theorem BSD_NormUnit_map_algebraMap_Q (q : ℚˣ) :
    BSD_SchaeferNormUnit_Q
        (Units.map
          (algebraMap ℚ BSD_SchaeferL_Q).toMonoidHom q)
      = q ^ 3 := by
  apply Units.ext
  rw [BSD_SchaeferNormUnit_apply_Q]
  have h1 : ((Units.map
        (algebraMap ℚ BSD_SchaeferL_Q).toMonoidHom q
        : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
      = BSD_SchaeferElt_Q (q : ℚ) 0 0 := by
    simp [BSD_SchaeferElt_Q]
  rw [h1, BSD_SchaeferNorm_formula_Q]
  simp [Units.val_pow_eq_pow_val]

/-- **`NormSq` is a section of the embedding** on
    representatives: `NormSq (ratClass [q]) = [q]`,
    since `q³ = q · (q·q)` and `q·q` is a square. -/
theorem BSD_NormSq_ratClassOf_mk_Q (q : ℚˣ) :
    BSD_SchaeferNormSq_Q
        (BSD_ratClassOf_Q (QuotientGroup.mk q))
      = QuotientGroup.mk q := by
  rw [BSD_ratClassOf_mk_Q, BSD_SchaeferNormSq_mk_Q,
    BSD_NormUnit_map_algebraMap_Q, QuotientGroup.eq,
    BSD_SchaeferSqSubRat_mem_Q]
  exact ⟨q⁻¹, by group⟩

/-- **`NormSq` is a section of the embedding**:
    `NormSq ∘ ratClassOf = id` on rational square
    classes. -/
theorem BSD_NormSq_ratClassOf_Q
    (r : BSD_SchaeferSqClassesRat_Q) :
    BSD_SchaeferNormSq_Q (BSD_ratClassOf_Q r) = r := by
  induction r using QuotientGroup.induction_on with
  | H q => exact BSD_NormSq_ratClassOf_mk_Q q

end Towers.BSD
