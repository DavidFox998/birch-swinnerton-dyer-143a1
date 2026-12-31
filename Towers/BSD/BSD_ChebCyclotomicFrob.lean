import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

/-!
# BSD_ChebCyclotomicFrob — CHEB brick CHEB-1: cyclotomic Frobenius over ℚ, consumer form

Programme CHEB (David's T-MEP FIRE CHEB PROGRAMME, 2026-12-31;
`SCOPE-CHEBOTAREV-RECORD-2026-12-31.md` §3). CHEB-1 is the
consumer-form restatement of Mathlib's landed cyclotomic
Frobenius computation
`IsCyclotomicExtension.Rat.galEquivZMod_stabilizer`
(`Mathlib/NumberTheory/NumberField/Cyclotomic/Galois.lean:132`):
the image of the decomposition group at a prime `P ∣ p`
(`p ∤ n`) under `galEquivZMod` is the cyclic subgroup generated
by the Frobenius class `[p] = ZMod.unitOfCoprime p hn`. The
consumer (CHEB-2, and downstream the norm-index core's counting
argument) cites the element form: *some* element of the
decomposition group maps to `[p]` — namely a generator of that
cyclic subgroup, and `[p]` is a generator of its own zpowers.
-/

namespace Towers.BSD

open NumberField IsCyclotomicExtension
open scoped Pointwise

variable (n : ℕ) [NeZero n] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {n} ℚ K]

/-- **Brick CHEB-1 — cyclotomic Frobenius over ℚ, consumer
    form.** Let `p` be a rational prime not dividing `n`
    (`hn : p.Coprime n`) and `P` a maximal prime of `𝓞 K`
    above `p`. Then some element `σ` of the decomposition
    group of `P` (the stabilizer of `P` under `Gal(K/ℚ)`)
    maps under `galEquivZMod` to the Frobenius class
    `[p] = ZMod.unitOfCoprime p hn`. -/
theorem BSD_Cheb_cyclotomic_frobenius_mem (p : ℕ) [Fact (Nat.Prime p)]
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})]
    (hn : p.Coprime n) :
    ∃ σ ∈ MulAction.stabilizer Gal(K/ℚ) P,
      IsCyclotomicExtension.Rat.galEquivZMod n K σ =
        ZMod.unitOfCoprime p hn := by
  have h := IsCyclotomicExtension.Rat.galEquivZMod_stabilizer n K p P hn
  have hmem : ZMod.unitOfCoprime p hn ∈
      (IsCyclotomicExtension.Rat.galEquivZMod n K).mapSubgroup
        (MulAction.stabilizer Gal(K/ℚ) P) := by
    rw [h]
    exact Subgroup.mem_zpowers_iff.mpr ⟨1, by simp⟩
  rw [MulEquiv.mapSubgroup_apply] at hmem
  obtain ⟨σ, hσ, hσeq⟩ := Subgroup.mem_map.mp hmem
  exact ⟨σ, hσ, hσeq⟩

end Towers.BSD
