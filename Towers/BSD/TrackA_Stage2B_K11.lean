import Towers.BSD.BSD_Stage0_Sockets
import Towers.BSD.TrackA_Stage2B_K9

/-!
# Track A, Stage 2B — K11: conditional discharge + exact gap
# (FIRE STAGE 2B, 2026-12-05)

Scratch module in tree-2b-trackA: NOT imported by Towers.lean,
NOT pushed. Against head bfdabd8e170190ee4c083589bc24c46f81009d44,
pin v4.36.0.

RESULT: the K11 socket `K11_SelmerBound_143a1` is discharged
modulo EXACTLY ONE named input, isolated below as
`corankOneInput143a1`:

    Nonempty (E143KPoints ⧸ D3 ≃+ ZMod 3)

— the 𝔽₃-corank of E(K)/3E(K) is exactly 1, where `D3` is the
3-divisible subgroup of TrackA_Stage2B_K9. The proof
(`trackA_K11_of_corank_one`) is complete and unconditional
given that input: it takes Sha := ZMod 2, Sel := ZMod 3,
f := (the given equivalence) ∘ (Kummer quotient map),
g := 0, and checks the three clauses of
`ShaSelmerExactSequence` directly — clause (i) is the quotient
kernel (= K6's content, via TrackA_Stage2B_K9), clause (ii) is
surjectivity of f, clause (iii) is that ZMod 2 has no nonzero
3-primary torsion (3^n acts as 1), and the 3-primary part of
ZMod 2 is finite since ZMod 2 is.

WHY THE INPUT IS FORCED (the gap is exact, not a shortcut):
any witness (Sha, Sel) of the socket has Sel ≃+ ZMod 3 and a
map f : E(K) →+ Sel whose kernel is exactly the 3-divisible
points (clause (i) of the boundary sequence). Since K6
(tree-proved) gives f yK ≠ 0, f is nonzero, hence surjective
onto the 3-element Sel; the first isomorphism theorem then
identifies E(K)/3E(K) with Sel ≃+ ZMod 3. So the socket is
equivalent, over the tree's proved facts, to the corank input.

WHY THE INPUT IS NOT AVAILABLE (the named gap): computing
E(K)/3E(K) ≅ (ℤ/3)^rank ⊕ (3-torsion contribution) requires
Mordell–Weil finite generation of E(K). Mathlib at pin
v4.36.0 has NO Mordell–Weil theorem (the tree itself carries
it as the named open `MordellWeil_OPEN`, MordellWeil.lean:57).
The tree's partial inputs — K6 (¬∃ Q, 3 • Q = yK) and
E3_trivial (E(K)[3] = 0, BSD_Stage2a_E3.lean:321) — are
necessary but insufficient: without finite generation,
E(K)/3E(K) is not determined (e.g. ℤ ⊕ ℤ[1/3] has
ℚ-rank 2 with mod-3 quotient of dimension 1). K11 is therefore
reported BLOCKED at exactly `corankOneInput143a1`, owner:
Mordell–Weil / Stage 3+ (per ASM-PROMOTION-PREP §A.5, the
long pole; no track owns it yet).

CONSEQUENCE FOR `trackA_K11_from_duality` (idlework
TrackA_K11_SelmerBound.lean): also BLOCKED. Its Track B
parameters enter as uninterpreted Props; Track B's banked
interface (TB_PoitouTateExactness_143a1, TB_SelmerBound_*,
per NAME-RECONCILIATION-DRAFT-2026-12-05) contains no
E(K)/3E(K)-corank statement, so no combination of the named
inputs supplies `corankOneInput143a1`. The Chebotarev sub-step
inside K11's citation is separately REFUTED at its drafted
abstraction (TrackA_Stage2B_Refutations.lean): as stated over
arbitrary localization maps it is false (take all loc = 0);
its genuine content is Chebotarev density in
K(E[3], 3⁻¹ȳ_K), and Mathlib at the pin has no Chebotarev
density theorem. Both gaps are recorded, neither is papered
over.
-/

namespace Towers.BSD

/-- **The exact missing input for K11**: E(K)/3E(K) has
    𝔽₃-corank exactly 1, as an additive equivalence with
    ZMod 3. Named here so the K11 gap is a single checkable
    statement. Its proof requires Mordell–Weil finite
    generation (absent at the pin) — see the module header. -/
def corankOneInput143a1 : Prop :=
  Nonempty (E143KPoints ⧸ D3 ≃+ ZMod 3)

/-- Helper: an additive equivalence reflects zero. -/
theorem addEquiv_eq_zero_iff {A B : Type} [AddGroup A] [AddGroup B]
    (e : A ≃+ B) (y : A) : e y = 0 ↔ y = 0 := by
  constructor
  · intro hy
    have h1 : e y = e 0 := by rw [hy, map_zero]
    exact e.toEquiv.injective h1
  · intro hy
    rw [hy, map_zero]

/-- **K11, discharged modulo the corank-1 input.** Given
    `E(K)/3E(K) ≃+ ZMod 3`, the socket `K11_SelmerBound_143a1`
    holds, with Sha := ZMod 2 and Sel := ZMod 3: the boundary
    exact sequence is the Kummer quotient map followed by the
    given equivalence (kernel exactly the 3-divisible points),
    and g := 0 (clause (ii) is f's surjectivity; clause (iii)
    is that the only 3-primary torsion element of ZMod 2 is 0,
    since 3^n acts on ZMod 2 as 1). -/
theorem trackA_K11_of_corank_one (h : corankOneInput143a1) :
    K11_SelmerBound_143a1 := by
  obtain ⟨e⟩ := h
  refine ⟨ZMod 2, ZMod 3, inferInstance, inferInstance,
    ⟨e.toAddMonoidHom.comp (QuotientAddGroup.mk' D3), 0, ?_, ?_, ?_⟩,
    fun x => ZModModule.char_nsmul_eq_zero 3 x,
    ⟨AddEquiv.refl (ZMod 3)⟩, inferInstance⟩
  · -- Clause (i): ker f = 3-divisible points.
    intro x
    constructor
    · intro hx
      have hx' : e (QuotientAddGroup.mk' D3 x) = 0 := hx
      have h0 : QuotientAddGroup.mk' D3 x = 0 :=
        (addEquiv_eq_zero_iff e _).mp hx'
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h0
      exact (D3_mem_iff x).mp h0
    · intro hx
      have h0 : QuotientAddGroup.mk' D3 x = 0 := by
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact (D3_mem_iff x).mpr hx
      show e (QuotientAddGroup.mk' D3 x) = 0
      rw [h0, map_zero]
  · -- Clause (ii): ker g = im f, with g = 0: f is surjective.
    intro x
    constructor
    · intro _
      obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk'_surjective D3 (e.symm x)
      refine ⟨y₀, ?_⟩
      show e (QuotientAddGroup.mk' D3 y₀) = x
      rw [hy₀, AddEquiv.apply_symm_apply]
    · intro _
      exact AddMonoidHom.zero_apply x
  · -- Clause (iii): every 3-primary element of ZMod 2 is hit by g = 0,
    -- i.e. is 0: 3^n acts on ZMod 2 as the identity.
    intro s hs
    obtain ⟨n, hn⟩ := hs
    have hs0 : s = 0 := by
      have hcast : ((3 ^ n : ℕ) : ZMod 2) = 1 := by
        rw [Nat.cast_pow, Nat.cast_ofNat,
          show (3 : ZMod 2) = 1 by decide, one_pow]
      have h2 : (3 ^ n) • s = ((3 ^ n : ℕ) : ZMod 2) * s :=
        nsmul_eq_mul _ _
      rw [h2, hcast, one_mul] at hn
      exact hn
    exact ⟨0, by rw [AddMonoidHom.zero_apply, hs0]⟩

end Towers.BSD
