import Mathlib
import Towers.BSD.BSD_HMW_BC_TAIL2

/-!
# BSD_HMW_BC_R43 — R4-3: the central order-`p` element

Brick R4-3 of 5 of the Route 4 repair of TAIL-5
(`TAIL5-REPAIR-SCOPING-2026-12-16.md` §5, decomposition;
`RULING-ROUTE4-2026-12-16.md`). Route 4 replaces the
scoped `(K, ↥F)` induction step by the inertia chain

`K ⊆ L^{G₀} ⊆ L^{G₁} ⊆ ↥F ⊆ L`,   `F := fixedField ⟨σ⟩`, `σ ∈ Z(G₁)`,

whose wild leg `(L^{G₁}, ↥F)` is a Galois pair exactly
because `⟨σ⟩ ⊲ G₁` — centrality of `σ` (R4-1,
`BSD_R41_isGalois_wild_pair`, consumes centrality in the
form `∀ τ ∈ G₁, τ * σ = σ * τ`). This brick produces the
element: writing `p := ringChar (𝓞 L ⧸ 𝔓)`, if
`G₁ ≠ ⊥` there is `σ ∈ Z(G₁)` with `orderOf σ = p`,
stated both in the centre's own form (§1) and in the
ambient commutation form R4-1 consumes (§2).

Proof. `G₁` is a `p`-group (TAIL-2,
`BSD_TAIL2_isPGroup`), finite and nontrivial when
`G₁ ≠ ⊥`; a finite `p`-group has nontrivial centre at
the pin (`IsPGroup.center_nontrivial`). The centre's
cardinal divides `|G₁| = p ^ a` (TAIL-2's cardinal form),
so is `p ^ b` with `b ≥ 1` by nontriviality, hence
`p ∣ |Z(G₁)|`, and Cauchy's theorem at the pin
(`exists_prime_orderOf_dvd_card`, the TAIL-2 pattern)
supplies an element of order exactly `p` in the centre.
Orders transport along the subgroup inclusions by
`orderOf_injective`; centrality transports by
`Subgroup.mem_center_iff` and the coercion's
multiplicativity.

PIN: build-head tree, Lean / Mathlib **v4.12.0**.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3
  still owes the A3-basis localised algebra package.
  Nothing here consumes it: the brick works over the
  pair `(K, L)` itself, inside the subgroup `G₁`.
* Budget `set_option` lines: none are used in this
  module.
* No (TAIL)-level or (c)-level claim is made: this is
  brick R4-3 of 5 of the Route 4 repair. `BSD_TAIL_bound`
  / `BSD_TAIL_inequality` do NOT land here; they land
  verbatim at the TAIL-5 re-fire (R4-5). R4-4 waits for
  David's separate word.
PORT NOTE (Route 1 S10, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: none — the file compiles at the new pin as extracted.
Original header above carried verbatim.
-/

open scoped NumberField nonZeroDivisors Pointwise Classical

namespace Towers.BSD

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
variable {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]

/-- **R4-3 §1 — the central element, in the centre's own
form.** If `G₁ ≠ ⊥`, the centre `Z(G₁)` of the wild
inertia group contains an element of order exactly
`p = ringChar (𝓞 L ⧸ 𝔓)`: `G₁` is a finite nontrivial
`p`-group (TAIL-2), its centre is nontrivial
(`IsPGroup.center_nontrivial`), the centre's cardinal
is a power of `p` greater than `1`, and Cauchy's theorem
at the pin applies inside the centre. -/
theorem BSD_R43_center_exists_orderOf_eq (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (hG1 : BSD_C2_ramificationGroup (K := K) 𝔓 1 ≠ ⊥) :
    ∃ σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1),
      σ ∈ Subgroup.center ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1) ∧
      orderOf σ = ringChar (𝓞 L ⧸ 𝔓) := by
  have hp : (ringChar (𝓞 L ⧸ 𝔓)).Prime :=
    BSD_TAIL2_residue_char_prime h𝔓0
  haveI : Fact (ringChar (𝓞 L ⧸ 𝔓)).Prime := ⟨hp⟩
  haveI : Nontrivial ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1) := by
    rw [Subgroup.nontrivial_iff_ne_bot]; exact hG1
  have hPG : IsPGroup (ringChar (𝓞 L ⧸ 𝔓))
      ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1) :=
    BSD_TAIL2_isPGroup (K := K) h𝔭0 h𝔓0 h𝔓𝔭
  haveI : Nontrivial ↥(Subgroup.center
      ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1)) :=
    hPG.center_nontrivial
  obtain ⟨a, ha⟩ := BSD_TAIL2_card_eq_pow (K := K) h𝔭0 h𝔓0 h𝔓𝔭
  have hdvd : Nat.card ↥(Subgroup.center
        ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1))
      ∣ Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1) :=
    Subgroup.card_subgroup_dvd_card _
  rw [ha] at hdvd
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hcard1 : 1 < Nat.card ↥(Subgroup.center
      ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1)) :=
    Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hb
    omega
  haveI : Fintype ↥(Subgroup.center
      ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1)) :=
    Fintype.ofFinite _
  have hpdvd : ringChar (𝓞 L ⧸ 𝔓) ∣ Fintype.card ↥(Subgroup.center
      ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1)) := by
    rw [← Nat.card_eq_fintype_card, hb]
    exact dvd_pow_self _ hb0
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card
    (ringChar (𝓞 L ⧸ 𝔓)) hpdvd
  refine ⟨z.1, z.2, ?_⟩
  have hinj := orderOf_injective
    (Subgroup.center ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1)).subtype
    (fun a b h => Subtype.ext h) z
  rw [hz] at hinj
  show orderOf ((Subgroup.center
    ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1)).subtype z)
    = ringChar (𝓞 L ⧸ 𝔓)
  exact hinj

/-- **R4-3 §2 — the central element, in the ambient form
R4-1 consumes.** If `G₁ ≠ ⊥`, there is
`σ ∈ BSD_C2_ramificationGroup 𝔓 1` with
`orderOf σ = p = ringChar (𝓞 L ⧸ 𝔓)` (σ read in
`L ≃ₐ[K] L` via the subgroup's coercion) which commutes
with every element of `G₁` — the centrality hypothesis
of `BSD_R41_isGalois_wild_pair`, hence `⟨σ⟩ ⊲ G₁` and
the wild leg `(L^{G₁}, ↥F)` is a Galois pair. Transport
of §1 along the inclusion `G₁ ↪ L ≃ₐ[K] L`. -/
theorem BSD_R43_exists_central_orderOf_eq (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (hG1 : BSD_C2_ramificationGroup (K := K) 𝔓 1 ≠ ⊥) :
    ∃ σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1,
      orderOf σ = ringChar (𝓞 L ⧸ 𝔓) ∧
      ∀ τ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1, τ * σ = σ * τ := by
  obtain ⟨σ₁, hσ₁Z, hσ₁ord⟩ :=
    BSD_R43_center_exists_orderOf_eq (K := K) h𝔭0 h𝔓0 h𝔓𝔭 hG1
  refine ⟨(σ₁ : L ≃ₐ[K] L), σ₁.2, ?_, ?_⟩
  · have hinj := orderOf_injective
      (BSD_C2_ramificationGroup (K := K) 𝔓 1).subtype
      (fun a b h => Subtype.ext h) σ₁
    rw [hσ₁ord] at hinj
    show orderOf ((BSD_C2_ramificationGroup (K := K) 𝔓 1).subtype σ₁)
      = ringChar (𝓞 L ⧸ 𝔓)
    exact hinj
  · intro τ hτ
    have hcomm := Subgroup.mem_center_iff.mp hσ₁Z ⟨τ, hτ⟩
    exact congrArg
      (fun x : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1) =>
        (x : L ≃ₐ[K] L)) hcomm

end Towers.BSD
