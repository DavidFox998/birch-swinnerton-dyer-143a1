/-
STATEMENT SCAFFOLDING — NOT A PROOF, NOT IN TOWERS.
Track B (Tate / Poitou–Tate) statement layer (i), SECOND LEVEL:
sub-lemma split of the local Tate pairing (TrackB_LocalTateDuality,
(i-b) `TB_LocalTatePairing_143a1`). Idle-work NEXT-BATCH 2f,
Box 2 scratch only. Statements only; nothing here is in the tree,
is pushed, or is cited by any gated file.

The split: (i-b)'s single ∃-package with two-sided
nondegeneracy decomposes into — a finiteness/size package for the
local groups at Kolyvagin primes (s0), left nondegeneracy alone
(s1), right nondegeneracy alone (s2), the single-prime form the
Chebotarev choice consumes (s3), and the recombination edge
(s4: the two halves, over the same package, give (i-b)). Each
sub-statement keeps the parent file's quantification style
(∃ group families + properties), so the split is over the SAME
packages the parent states — no new vocabulary.
-/
import Towers.BSD.BSD_Stage0_Grounded
import Towers.BSD.BSD_Stage0_Sockets
import Towers.BSD.BSD_Stage0_ShaFiniteness
import TrackB_LocalTateDuality

namespace Towers.BSD

/-- **TB (i-s0) — Local groups at Kolyvagin primes are finite
    and killed by 3**: the size package underneath the pairing.
    Local Tate duality for E[3]-coefficients lives on finite
    𝔽₃-vector spaces; this is the finiteness half of that fact,
    stated separately because the Poitou–Tate dimension count
    consumes size data independently of the pairing itself.
    STATEMENT ONLY. -/
def TB_LocalGroupsFinite_143a1 : Prop :=
  ∃ (Hs Hf : ℕ → Type) (_ : ∀ ℓ, AddCommGroup (Hs ℓ))
    (_ : ∀ ℓ, AddCommGroup (Hf ℓ)),
    ∀ ℓ, IsKolyvaginPrime ℓ →
      Finite (Hs ℓ) ∧ Finite (Hf ℓ) ∧
      (∀ x : Hs ℓ, 3 • x = 0) ∧ (∀ y : Hf ℓ, 3 • y = 0)

/-- **TB (i-s1) — Left nondegeneracy alone**: the pairing package
    of (i-b) with only the singular-side nondegeneracy (the map
    `x ↦ pairing ℓ x ·` has trivial kernel at every Kolyvagin
    prime). STATEMENT ONLY. -/
def TB_LocalPairing_leftNondeg_143a1 : Prop :=
  ∃ (Hs Hf : ℕ → Type) (_ : ∀ ℓ, AddCommGroup (Hs ℓ))
    (_ : ∀ ℓ, AddCommGroup (Hf ℓ))
    (pairing : ∀ ℓ, Hs ℓ →+ (Hf ℓ →+ ZMod 3)),
    ∀ ℓ, IsKolyvaginPrime ℓ →
      ∀ x : Hs ℓ, (∀ y : Hf ℓ, pairing ℓ x y = 0) → x = 0

/-- **TB (i-s2) — Right nondegeneracy alone**: the pairing
    package of (i-b) with only the finite-side nondegeneracy
    (the map `y ↦ pairing ℓ · y` has trivial kernel at every
    Kolyvagin prime). STATEMENT ONLY. -/
def TB_LocalPairing_rightNondeg_143a1 : Prop :=
  ∃ (Hs Hf : ℕ → Type) (_ : ∀ ℓ, AddCommGroup (Hs ℓ))
    (_ : ∀ ℓ, AddCommGroup (Hf ℓ))
    (pairing : ∀ ℓ, Hs ℓ →+ (Hf ℓ →+ ZMod 3)),
    ∀ ℓ, IsKolyvaginPrime ℓ →
      ∀ y : Hf ℓ, (∀ x : Hs ℓ, pairing ℓ x y = 0) → y = 0

/-- **TB (i-s3) — Single-prime pairing**: at one fixed Kolyvagin
    prime ℓ, the local groups and a two-sided nondegenerate
    pairing exist. This is the per-prime form: Kolyvagin's
    argument chooses primes one at a time (Chebotarev), and the
    finite–singular comparison at ℓ consumes the duality at ℓ
    alone, not the whole family at once. STATEMENT ONLY. -/
def TB_LocalPairing_atPrime_143a1 : Prop :=
  ∀ ℓ, IsKolyvaginPrime ℓ →
    ∃ (Hs Hf : Type) (_ : AddCommGroup Hs) (_ : AddCommGroup Hf)
      (pairing : Hs →+ (Hf →+ ZMod 3)),
      (∀ x : Hs, (∀ y : Hf, pairing x y = 0) → x = 0) ∧
      (∀ y : Hf, (∀ x : Hs, pairing x y = 0) → y = 0)

/-- **TB (i-s4) — Recombination edge**: the left and right
    halves, held over (possibly different) packages, yield the
    parent pairing statement (i-b). Stated as an implication so
    the registry records the split's assembly exactly.
    STATEMENT ONLY. -/
def TB_LocalPairing_halvesCombine_143a1 : Prop :=
  TB_LocalPairing_leftNondeg_143a1 →
  TB_LocalPairing_rightNondeg_143a1 →
  TB_LocalTatePairing_143a1

end Towers.BSD
