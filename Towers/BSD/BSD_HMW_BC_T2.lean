import Mathlib
import Towers.BSD.BSD_HMW_BC_T1

-- TC budget for this file (recorded in the header): at this
-- pin, typeclass search for the additive structures on
-- `↥(integralClosure (𝓞 K) (AlgebraicClosure L))` and on its
-- ideal quotients exceeds the default `synthInstance`
-- heartbeat budget in the number-field context. The searches
-- do terminate (measured: they resolve at 400k heartbeats to
-- the canonical instances — `NonUnitalNonAssocSemiring.
-- toAddCommMonoid` for the subalgebra sort, `Submodule.
-- Quotient.addCommGroup` for the quotient). The bump below
-- only widens the search budget; it changes no instance, no
-- statement, and no proof term's meaning.
set_option synthInstance.maxHeartbeats 400000
-- The same context makes defeq/whnf checks around
-- `↥(integralClosure (𝓞 K) (AlgebraicClosure L))` and its
-- ideal quotients expensive at this pin (the algebraic
-- closure's quotient representation unfolds heavily); the
-- main elaboration budget is widened alongside. Both bumps
-- are budget-only: no instance, statement, or proof meaning
-- changes.
set_option maxHeartbeats 1600000

/-!
# BSD_HMW_BC_T2 — (b) programme theory build, brick T2: trace-mod-𝔓 decomposition

Programme fire: David's word 2026-12-12 10:19 PST (FIRE — BEGIN
TRACE DECOMPOSITION THEORY BUILD), brick T2 of four, under the
(b)+(c) programme's founding scoping
`BC-PROGRAMME-SCOPING-2026-12-11.md` (16df2993…) and the two
bridge-stop records `RECORD-B2-2026-12-12.md` (d2d29085…) and
`RECORD-B3-2026-12-12.md` (c46379e2…). Pin v4.12.0, build-head
tree. This module is banked in the programme's bank first and
landed byte-identical; no landed file is edited by it. T1
landed immediately before it (commit ab3c8026…).

## What T2 is

The core of the theory build: B2's absence 2 — "no
trace-with-quotient statement, no grouping by primes above
`𝔭`, no reduction" anywhere at this pin. T2 builds the trace
decomposition on top of T1's grouping language:

1. **The grouped trace identity in `Ω`** (`BSD_T2_trace_grouped`).
   For `x : L`, the pin's global identity
   `trace_eq_sum_embeddings`
   (`algebraMap K Ω (trace K L x) = ∑ σ : L →ₐ[K] Ω, σ x`)
   with its right-hand side regrouped by T1's fibre partition:
   the sum over all embeddings is the sum over the primes
   above `𝔭` of the sums over the fibres of the grouping
   `σ ↦ BSD_T1_inducedPrime σ 𝔍`.

2. **The trace element** (`BSD_T2_traceElem`). For `x : 𝓞 L`,
   the trace `Algebra.trace K L x` is integral over `𝓞 K`
   (the pin's `Algebra.isIntegral_trace` applied to A2's
   integral-closure package), transported into the algebraic
   closure along `algebraMap K Ω` (integrality transported by
   `Polynomial.hom_eval₂` along the tower
   `𝓞 K → K → Ω`, `BSD_T2_isIntegral_trace`), packaged as an
   element of `↥(integralClosure (𝓞 K) Ω)` — the element whose
   reduction mod `𝔍` the decomposition computes.

3. **The reduced grouped decomposition**
   (`BSD_T2_trace_reduced_grouped`). Reducing the grouped
   identity mod `𝔍`: in `↥(integralClosure (𝓞 K) Ω) ⧸ 𝔍`,
   `mk 𝔍 (traceElem x)` equals the sum over the primes above
   `𝔭` of the sums over the fibres of `mk 𝔍 (embMap σ x)`.

4. **Residue compatibility** (`BSD_T2_residue_compat`). For
   `σ` in the fibre over `𝔓`, the residue `mk 𝔍 (embMap σ x)`
   depends only on `x mod 𝔓`: if `x - y ∈ 𝔓` then the two
   residues are equal. This is T1's membership relation
   `x ∈ inducedPrime σ 𝔍 ↔ embMap σ x ∈ 𝔍` read in the
   quotient.

## What T2 is not

The decomposition is a sum over EMBEDDINGS grouped by induced
prime, reduced in the quotient `↥(integralClosure (𝓞 K) Ω) ⧸ 𝔍`.
T2 does NOT identify a fibre sum's residue with a residue-field
trace `tr_{k(𝔓)/k(𝔭)}` of `x mod 𝔓`, and does NOT carry the
ramification multiplicity `e`: that residue-field form is the
remaining content B4's separability package must supply, and
nothing here pre-empts it. No different, no relNorm, no
factorisation exponent is computed. B1's prime-local identity
is not proved here and is not claimed anywhere in the theory
build: it stands only when T1–T4 all stand and B4 + B5
assemble, on David's later fires. No `axiom`, no `opaque`, no
`sorry`, no `native_decide` in this file. `DecidableEq` on
ideals is taken from `Classical` throughout, as in T1.

BSD: OPEN (Clay). Classical trio. No Clay claim.
PORT NOTE (Route 1 S4, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: none — the file compiles at the new pin as written.
Original header above carried verbatim.
-/

namespace Towers.BSD

open scoped NumberField Classical

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-! ### §1. The grouped trace identity in `Ω` -/

/-- **T2 §1 — the grouped trace identity.** The pin's
`trace_eq_sum_embeddings`, regrouped by T1's fibre partition:
the trace of `x : L`, mapped into `Ω = AlgebraicClosure L`,
is the sum over the primes above `𝔭` of the sums over the
fibres of embeddings inducing each prime. -/
theorem BSD_T2_trace_grouped {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsMaximal)
    (h𝔭0 : 𝔭 ≠ ⊥)
    (𝔍 : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) (h𝔍 : 𝔍.IsPrime)
    (h𝔍o : 𝔍.comap (algebraMap (𝓞 K)
      ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) = 𝔭) (x : L) :
    algebraMap K (AlgebraicClosure L) (Algebra.trace K L x)
      = ∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭, ∑ σ ∈ BSD_T1_fiber 𝔭 𝔍 𝔓, σ x := by
  rw [trace_eq_sum_embeddings]
  exact BSD_T1_sum_fiberwise h𝔭 h𝔭0 𝔍 h𝔍 h𝔍o (fun σ => σ x)

/-! ### §2. The trace element -/

/-- **T2 §2 — integrality of the coercion.** A2's package
delivers `x : 𝓞 L` integral over `𝓞 K` as an element of
`𝓞 L`; its coercion `(x : L)` is integral over `𝓞 K` in
`L`: the witnessing polynomial is transported by
`Polynomial.hom_eval₂` along the tower `𝓞 K → 𝓞 L → L`. -/
theorem BSD_T2_isIntegral_coe (x : 𝓞 L) : IsIntegral (𝓞 K) (x : L) := by
  obtain ⟨p, hpmonic, hp0⟩ := IsIntegralClosure.isIntegral (𝓞 K) L x
  refine ⟨p, hpmonic, ?_⟩
  have hcomp : (algebraMap (𝓞 L) L).comp (algebraMap (𝓞 K) (𝓞 L))
      = algebraMap (𝓞 K) L := IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 L) L
  have h2 : (algebraMap (𝓞 L) L) (Polynomial.eval₂ (algebraMap (𝓞 K) (𝓞 L)) x p)
      = Polynomial.eval₂ (algebraMap (𝓞 K) L) (x : L) p := by
    rw [Polynomial.hom_eval₂, hcomp]
  rw [hp0, map_zero] at h2
  exact h2.symm

/-- **T2 §2 — integrality of the transported trace.** The
trace of an integral element is integral over `𝓞 K`
(`Algebra.isIntegral_trace` on `BSD_T2_isIntegral_coe`), and
its image in `Ω` under `algebraMap K Ω` remains integral
over `𝓞 K`: the witnessing polynomial is transported by
`Polynomial.hom_eval₂` along the tower `𝓞 K → K → Ω`. -/
theorem BSD_T2_isIntegral_trace (x : 𝓞 L) :
    IsIntegral (𝓞 K)
      (algebraMap K (AlgebraicClosure L) (Algebra.trace K L (x : L))) := by
  obtain ⟨p, hpmonic, hp0⟩ := Algebra.isIntegral_trace (R := 𝓞 K) (L := K) (F := L)
    (BSD_T2_isIntegral_coe x)
  refine ⟨p, hpmonic, ?_⟩
  have hcomp : (algebraMap K (AlgebraicClosure L)).comp (algebraMap (𝓞 K) K)
      = algebraMap (𝓞 K) (AlgebraicClosure L) :=
    IsScalarTower.algebraMap_eq (𝓞 K) K _
  have h2 : (algebraMap K (AlgebraicClosure L))
        (Polynomial.eval₂ (algebraMap (𝓞 K) K) (Algebra.trace K L (x : L)) p)
      = Polynomial.eval₂ (algebraMap (𝓞 K) (AlgebraicClosure L))
          (algebraMap K (AlgebraicClosure L) (Algebra.trace K L (x : L))) p := by
    rw [Polynomial.hom_eval₂, hcomp]

  rw [hp0, map_zero] at h2
  exact h2.symm

/-- **T2 §2 — the trace element.** For `x : 𝓞 L`, the
element of `↥(integralClosure (𝓞 K) Ω)` underlying the
transported trace. -/
noncomputable def BSD_T2_traceElem (x : 𝓞 L) :
    ↥(integralClosure (𝓞 K) (AlgebraicClosure L)) :=
  ⟨algebraMap K (AlgebraicClosure L) (Algebra.trace K L (x : L)),
    BSD_T2_isIntegral_trace x⟩

/-! ### §3. The reduced grouped decomposition -/

/-- **T2 §3 — the trace element is the grouped sum in
`𝓞 Ω`.** -/
theorem BSD_T2_traceElem_eq_grouped {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsMaximal)
    (h𝔭0 : 𝔭 ≠ ⊥)
    (𝔍 : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) (h𝔍 : 𝔍.IsPrime)
    (h𝔍o : 𝔍.comap (algebraMap (𝓞 K)
      ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) = 𝔭) (x : 𝓞 L) :
    BSD_T2_traceElem x
      = ∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭, ∑ σ ∈ BSD_T1_fiber 𝔭 𝔍 𝔓,
          BSD_T1_embMap σ x := by
  apply Subtype.ext
  show (integralClosure (𝓞 K) (AlgebraicClosure L)).subtype (BSD_T2_traceElem x)
      = (integralClosure (𝓞 K) (AlgebraicClosure L)).subtype
          (∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭, ∑ σ ∈ BSD_T1_fiber 𝔭 𝔍 𝔓,
            BSD_T1_embMap σ x)
  simp only [map_sum]
  exact BSD_T2_trace_grouped h𝔭 h𝔭0 𝔍 h𝔍 h𝔍o (x : L)

/-- **T2 §3 — the reduced grouped decomposition.** Mod `𝔍`,
the trace element's residue is the sum over the primes above
`𝔭` of the sums over the fibres of the residues of the
restricted embeddings. -/
theorem BSD_T2_trace_reduced_grouped {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsMaximal)
    (h𝔭0 : 𝔭 ≠ ⊥)
    (𝔍 : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) (h𝔍 : 𝔍.IsPrime)
    (h𝔍o : 𝔍.comap (algebraMap (𝓞 K)
      ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) = 𝔭) (x : 𝓞 L) :
    (Ideal.Quotient.mk 𝔍) (BSD_T2_traceElem x)
      = ∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭, ∑ σ ∈ BSD_T1_fiber 𝔭 𝔍 𝔓,
          (Ideal.Quotient.mk 𝔍) (BSD_T1_embMap σ x) := by
  rw [BSD_T2_traceElem_eq_grouped h𝔭 h𝔭0 𝔍 h𝔍 h𝔍o x]
  simp only [map_sum]

/-! ### §4. Residue compatibility -/

/-- **T2 §4 — residue compatibility.** For `σ` in the fibre
over `𝔓`, the residue of `embMap σ x` mod `𝔍` depends only
on `x mod 𝔓`: if `x - y ∈ 𝔓`, the residues agree. -/
theorem BSD_T2_residue_compat {𝔭 : Ideal (𝓞 K)}
    {𝔍 : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L))}
    {𝔓 : Ideal (𝓞 L)} {σ : L →ₐ[K] AlgebraicClosure L}
    (hσ : σ ∈ BSD_T1_fiber 𝔭 𝔍 𝔓) (x y : 𝓞 L) (hxy : x - y ∈ 𝔓) :
    (Ideal.Quotient.mk 𝔍) (BSD_T1_embMap σ x)
      = (Ideal.Quotient.mk 𝔍) (BSD_T1_embMap σ y) := by
  have hP : BSD_T1_inducedPrime σ 𝔍 = 𝔓 := BSD_T1_mem_fiber.mp hσ
  have hmem : BSD_T1_embMap σ (x - y) ∈ 𝔍 := by
    rw [← BSD_T1_mem_inducedPrime, hP]
    exact hxy
  have h0 : (Ideal.Quotient.mk 𝔍) (BSD_T1_embMap σ (x - y)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

end Towers.BSD
