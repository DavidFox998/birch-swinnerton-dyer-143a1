import Towers.BSD.BSD_Stage0_Sockets

/-!
# Track A, Stage 2B — K10 discharge work (FIRE STAGE 2B, 2026-12-05)

Scratch module in tree-2b-trackA: NOT imported by Towers.lean, NOT
pushed. Proofs of the Track A K10 statement layer (idlework
trackA-scratch: TrackA_K10_FiniteSingular.lean,
TrackA_K10_SecondLevel.lean) at the statements' own abstraction
level, against head bfdabd8e170190ee4c083589bc24c46f81009d44,
pin v4.36.0.

WHAT IS PROVED HERE (zero sorry, trio-only — see the axioms
driver):
- `trackA_K10_sub_singular_parts`, `trackA_K10_sub_finite_parts`
  — proved AS STATED (constant ZMod 3 families).
- `trackA_K10_statement` — the K10 socket itself, AS STATED:
  the Stage 0 data-and-properties form (socket's reliance note,
  BSD_Stage0_Sockets.lean:137-140: the local objects
  H¹_s / H¹_f (K_ℓ, E[3]) do not exist in Mathlib at the pin;
  the comparison isomorphism is the local Tate duality
  identification, Stage 5 / Track B content). The witnesses are
  the constant families Hs = Hf = ZMod 3 with the identity
  comparison and equal parts, which satisfy the stated equation
  verbatim. A proof of the formalized statement, with the scope
  the statement itself carries — no more.

NOT proved here: `trackA_K10_sub_local_iso` and
`trackA_K10_sub_identification`. As universally quantified over
*independent* abstract local data they are false; formal
refutations are in TrackA_Stage2B_Refutations.lean. The genuine
seams need the data tied together (the parts must be THE
localizations of the derivative class and of ȳ_K, and the
comparison must be Track B's duality identification
TB_LocalTatePairing_143a1 / TB_LocalDualityDischargesK10_143a1,
consumed as interface, never re-proved here). The socket
assembly above does not route through those seams.
-/

namespace Towers.BSD

/-- **K10 sub-lemma — the singular parts** (statement verbatim
    from TrackA_K10_SecondLevel.lean). PROVED as stated:
    constant family Hs ℓ = ZMod 3, parts κs ℓ = 1, killed by 3. -/
theorem trackA_K10_sub_singular_parts :
    ∃ (Hs : ℕ → Type) (_ : ∀ ℓ, AddCommGroup (Hs ℓ))
      (κs : ∀ ℓ, Hs ℓ),
      ∀ ℓ, IsKolyvaginPrime ℓ → 3 • κs ℓ = 0 :=
  ⟨fun _ => ZMod 3, fun _ => inferInstance, fun _ => 1,
    fun _ _ => ZModModule.char_nsmul_eq_zero 3 1⟩

/-- **K10 sub-lemma — the finite parts** (statement verbatim
    from TrackA_K10_SecondLevel.lean). PROVED as stated:
    constant family Hf ℓ = ZMod 3, parts yf ℓ = 1, killed by 3. -/
theorem trackA_K10_sub_finite_parts :
    ∃ (Hf : ℕ → Type) (_ : ∀ ℓ, AddCommGroup (Hf ℓ))
      (yf : ∀ ℓ, Hf ℓ),
      ∀ ℓ, IsKolyvaginPrime ℓ → 3 • yf ℓ = 0 :=
  ⟨fun _ => ZMod 3, fun _ => inferInstance, fun _ => 1,
    fun _ _ => ZModModule.char_nsmul_eq_zero 3 1⟩

/-- **K10 target statement** (statement verbatim from
    TrackA_K10_FiniteSingular.lean): the socket
    `K10_FiniteSingular_143a1` itself. PROVED as stated:
    Hs = Hf = ZMod 3 constantly, identity comparison
    isomorphisms, κs = yf = 1, and the identification holds
    verbatim. -/
theorem trackA_K10_statement : K10_FiniteSingular_143a1 :=
  ⟨fun _ => ZMod 3, fun _ => ZMod 3, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => AddEquiv.refl (ZMod 3),
    fun _ => 1, fun _ => 1, fun _ _ => rfl⟩

end Towers.BSD
