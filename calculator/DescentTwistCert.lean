/-
  SCRATCH — 2-descent Selmer certificate for E^T, the -43 twist of
  143a1: E^T = [0, 1, 1, -2465, 170707], conductor 264407 = 11*13*43^2.
  NOT part of the tree. Companion data: r1-twist/certificate-data-twist.json,
  r1-twist/CERTIFICATE-R1-TWIST-2026-11-30.md.

  SCOPE — what this file machine-checks, and what it does not.
  Coordinates: F2^9 masks, bit i = exponent of basis element i of
  L*(S,2), basis [-1, eps, pi2, pi11a, pi11b, pi13a, pi13b, pi43a, pi43b]
  for the descent algebra L = Q[t]/(t^3 + 4t^2 - 39440t + 10925264)
  (disc -44, class number 1, certified by PARI bnfcertify;
  S = {2, 11, 13, 43, oo}).
  This file verifies, by `decide`, the finite linear algebra of the
  certificate: the norm-kernel of the computed norm map is the stated
  16-element set, and the kernel of the full 18-row condition matrix
  (5 norm rows + 13 local-condition rows) is exactly {0}:
  dim Sel^(2)(E^T/Q) = 0, hence rank E^T(Q) = 0 and Sha(E^T)[2] = 0.
  It also checks the witness arithmetic G_T(0) = 682829 = 2^2 in ZMod 11,
  G_T(3) = 653393 = 1 mod 8 (a square in Q_2), G_T(358) = 0 in ZMod 43.
  NOT proved here (cited framework, as elsewhere on the sheet):
  the Schaefer/Simon identification of Sel^(2) with these algebra
  conditions, and Tate local duality / the local dimension formula
  behind the sampled local images' dimensions. The local image lines
  themselves are computed data, recorded in the certificate document
  with their point witnesses; the v=43 image (additive reduction, the
  first such prime in this machinery) is load-bearing: the ker N
  element 001000001 is excluded only at v=43.
-/
import Mathlib.Tactic

set_option maxRecDepth 16384

namespace ScratchDescentTwist

/-- F2 dot product of two 9-bit masks, by structural recursion on bits
    (kernel-reducible; Nat.popCount is not). -/
def dotpBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | (f + 1), r, c => ((r % 2) * (c % 2) + dotpBits f (r / 2) (c / 2)) % 2

def dotp (r c : Nat) : Nat := dotpBits 9 r c

/-- Norm map rows (square-class of the norm, over (-1, 2, 11, 13, 43)). -/
def normRows : List Nat := [347, 4, 24, 32, 128]

/-- All 18 condition rows: 5 norm rows + 13 local-condition rows
    (4 at v=2, 3 at v=11, 3 at v=13, 3 at v=43, pulled back to global
    coords). -/
def condRows : List Nat := [347, 4, 24, 32, 128, 4, 2, 451, 184, 8, 503, 16, 32, 410, 422, 128, 47, 496]

/-- The norm-kernel is exactly the 16 listed masks. -/
theorem kerN_masks :
    ∀ c ∈ List.range 512, (∀ r ∈ normRows, dotp r c = 0)
      ↔ c ∈ [0, 3, 24, 27, 65, 66, 89, 90, 257, 258, 281, 282, 320, 323, 344, 347] := by decide

/-- The full Selmer condition kernel is exactly {0}:
    dim Sel^(2)(E^T/Q) = 0. -/
theorem sel_masks :
    ∀ c ∈ List.range 512, (∀ r ∈ condRows, dotp r c = 0)
      ↔ c = 0 := by decide

/-- Local witness arithmetic at v=11: G_T(0) = 682829, a square in
    Q_11 since 682829 = 4 in ZMod 11. -/
theorem G_zero : 4 * 0^3 + 4 * 0^2 - 9860 * 0 + 682829 = (682829 : ℤ) := by norm_num
theorem legendre_682829_11 : ∃ a : ZMod 11, a^2 = 682829 := ⟨2, by decide⟩

/-- Local witness arithmetic at v=2: G_T(3) = 653393 = 1 mod 8,
    a square in Q_2. -/
theorem G_three : 4 * 3^3 + 4 * 3^2 - 9860 * 3 + 682829 = (653393 : ℤ) := by norm_num
theorem G_three_mod8 : (653393 : ZMod 8) = 1 := by decide

/-- Local witness arithmetic at v=43: G_T(358) = 181196453 = 0 in
    ZMod 43 (the sampled fiber point is the mod-43 root of G_T). -/
theorem G_358 : 4 * 358^3 + 4 * 358^2 - 9860 * 358 + 682829 = (181196453 : ℤ) := by norm_num
theorem G_358_mod43 : (181196453 : ZMod 43) = 0 := by decide

end ScratchDescentTwist

#print axioms ScratchDescentTwist.kerN_masks
#print axioms ScratchDescentTwist.sel_masks
#print axioms ScratchDescentTwist.legendre_682829_11
