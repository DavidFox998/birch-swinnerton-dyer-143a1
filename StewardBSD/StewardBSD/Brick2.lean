import StewardBSD.Field
import StewardBSD.Commands
/-! # Brick 2 — the descent-data ledger, recounted from definitions

Each ledger entry below names the house object it recounts, with its source file and line in the house tree at
head 48a9e6a (hashes in PINS). It restates that object in Steward's own arithmetic (Field.lean) and recounts it
with a kernel-checked computation (`decide`). Nothing is imported from the house. The value types are kept as they
stand:
- PROVED: the identity or value is checked here, exactly.
- COMPUTED: a finite computation stated here, whose reading as a statement about 𝓞_L needs theory that is not
  formalized here. The theory is named.
- CITED: a house fact this brick depends on but does not recount (for example ideal-theoretic primality). It is
  recorded with its source pin and never upgraded. -/
namespace StewardBSD

/-! ## The house elements, transcribed exactly (θ-basis, as Elt(a, b, c) = a + bθ + cθ²) -/
/-- BSD_SchaeferSUnits.lean:214 — ε = Elt(5/13, −7/26, 1/52). -/
def eps : El := ⟨20, -14, 1, 52⟩
/-- BSD_SchaeferLocalCondI.lean:41 — w₃ = ε² − ε + 1. -/
def w3 : El := add (add (mul eps eps) (neg eps)) (ofInt 1)
/-- BSD_SchaeferSUnits.lean:233 — π₂ = Elt(8/13, 7/26, −1/52). -/
def pi2 : El := ⟨32, 14, -1, 52⟩
/-- BSD_SchaeferSUnits.lean:252 — π₁₁ₐ = Elt(−3/13, −7/13, 1/26). -/
def pi11a : El := ⟨-6, -14, 1, 26⟩
/-- BSD_SchaeferSUnits.lean:271 — π₁₁ᵦ = Elt(15/13, −4/13, 3/52). -/
def pi11b : El := ⟨60, -16, 3, 52⟩
/-- BSD_SchaeferSUnits.lean:290 — π₁₃ₐ = Elt(−19/13, −1/13, 1/13). -/
def pi13a : El := ⟨-19, -1, 1, 13⟩
/-- BSD_SchaeferSUnits.lean:309 — π₁₃ᵦ = 3 − θ. -/
def pi13b : El := ⟨3, -1, 0, 1⟩
/-- BSD_SchaeferF2Assembly.lean:206 — w = Elt(2/13, −4/13, 3/52) in 16 − θ = (θ − 3)·w². -/
def w16 : El := ⟨8, -16, 3, 52⟩
/-- BSD_SchaeferBplusBetaE2.lean:37 — w′ = Elt(16/13, 7/13, −1/26) in f′(θ) = (−1)·π₁₁ᵦ·π₁₃ᵦ·w′². -/
def wf : El := ⟨32, 14, -1, 26⟩

def sixteenMinusTheta : El := ⟨16, -1, 0, 1⟩
def thetaMinusThree : El := ⟨-3, 1, 0, 1⟩
/-- f′(θ) = 3θ² − 8θ − 16. -/
def fprime : El := ⟨-16, -8, 3, 1⟩

/-! ## L1 — the field: the cubic, no rational root, discriminant -/
-- L1a [PROVED] The cubic f = X³ − 4X² − 16X − 112 (BSD_SchaeferAlgebra.lean:47).
theorem L1a_coeffs : (f2, f1, f0) = (-4, -16, -112) := rfl
/-- The positive divisors of 112, complete. -/
def divs112 : List Int := [1, 2, 4, 7, 8, 14, 16, 28, 56, 112]
-- L1b [PROVED] the divisor list of 112 is complete (every k ≤ 112 dividing 112 is listed).
theorem L1b_divs_complete : (List.range 113).all (fun k => (112 % (k : Int) == 0 && k ≠ 0) == divs112.contains k) = true := by decide
-- L1c [PROVED] f has no root among ±(divisors of 112). [COMPUTED reading: with the rational root theorem, not
-- formalized here, f has no rational root and so is irreducible over ℚ, being a cubic.]
theorem L1c_no_integer_root : divs112.all (fun r => fAt r != 0 && fAt (-r) != 0) = true := by decide
-- L1d [PROVED] disc(f) = −475904 = −44 · 104².
theorem L1d_disc : disc = -475904 ∧ disc = -44 * 104 ^ 2 := by decide

/-! ## L2 — the unit ε, w₃, and the integral basis -/
-- L2a [PROVED] N(ε) = −1 (house: BSD_SchaeferSUnits.lean:217).
theorem L2a_norm_eps : normIs eps (-1) = true := by decide
-- L2b [PROVED] ε is integral; its characteristic polynomial is X³ − X² + X + 1.
theorem L2b_eps_integral : integral eps = true := by decide
theorem L2b_eps_charpoly : (tr3 (mcols eps.num), min2 (mcols eps.num), det3 (mcols eps.num))
    = (52, 52 ^ 2, -(52 ^ 3)) := by decide
-- L2c [PROVED] w₃ = ε² − ε + 1 = −ε⁻¹, that is ε·w₃ = −1 (house: BSD_SchaeferLocalCondI.lean:39–41).
theorem L2c_eps_w3 : same (mul eps w3) (ofInt (-1)) = true := by decide
-- L2d [PROVED] θ = 4 − 6ε + 2ε²: θ lies in ℤ[ε].
theorem L2d_theta_in_Zeps : same θ (add (add (ofInt 4) (mul (ofInt (-6)) eps)) (mul (ofInt 2) (mul eps eps))) = true := by
  decide
-- L2e [PROVED] disc(X³ − X² + X + 1) = −44, the house's disc L (BSD_SchaeferSUnits.lean:12). [CITED: that
-- ℤ[ε] = 𝓞_L, i.e. disc L = −44, is the house's PARI measurement; −44 is not squarefree, so maximality at 2 is not
-- recounted here.]
theorem L2e_disc_eps : ((-1 : Int)) ^ 2 * 1 ^ 2 - 4 * 1 ^ 3 - 4 * (-1) ^ 3 * 1 - 27 * 1 ^ 2 + 18 * (-1) * 1 * 1 = -44 := by
  decide

/-! ## L3 — the prime generators and the factorizations of 2, 11, 13 -/
-- L3a [PROVED] norms: N(π₂) = 2, N(π₁₁ₐ) = −11, N(π₁₁ᵦ) = 11, N(π₁₃ₐ) = 13, N(π₁₃ᵦ) = −169.
theorem L3a_norms : normIs pi2 2 && normIs pi11a (-11) && normIs pi11b 11 && normIs pi13a 13 && normIs pi13b (-169)
    = true := by decide
-- L3b [PROVED] all five generators are integral.
theorem L3b_integral : integral pi2 && integral pi11a && integral pi11b && integral pi13a && integral pi13b = true := by
  decide
-- L3c [PROVED] the element factorizations (house: SUnitPrimes.lean:191, 874, 890):
--   2 = −ε·π₂³,   −11 = π₁₁ₐ·π₁₁ᵦ²,   −13 = π₁₃ₐ·π₁₃ᵦ.
theorem L3c_two : same (ofInt 2) (neg (mul eps (mul pi2 (mul pi2 pi2)))) = true := by decide
theorem L3c_eleven : same (ofInt (-11)) (mul pi11a (mul pi11b pi11b)) = true := by decide
theorem L3c_thirteen : same (ofInt (-13)) (mul pi13a pi13b) = true := by decide
-- L3d [CITED, not recounted] the ideal factorizations (2) = 𝔭₂³, (11) = 𝔭₁₁ₐ·𝔭₁₁ᵦ², (13) = 𝔭₁₃ₐ·𝔭₁₃ᵦ with each
-- (π) prime (house: SUnitPrimes.lean:904, 917, 941). L3a–L3c are their element-level content. The ideal-theoretic
-- step (an integral element of prime norm generates a prime) is house theory, not recounted.

/-! ## L4 — the residues (via 𝓞_L = ℤ[ε], cited at L2e) -/
/-- The house elements on the basis 1, ε, ε² (recounted identities below). -/
def inEps (x : El) (u v w : Int) : Bool := same x (add (add (ofInt u) (mul (ofInt v) eps)) (mul (ofInt w) (mul eps eps)))
-- L4a [PROVED] coordinates on 1, ε, ε²: π₂ = 1 − ε; π₁₁ₐ = −1 + 2ε; π₁₁ᵦ = 2 + ε²; π₁₃ₐ = 1 − 2ε + 2ε²;
--   π₁₃ᵦ = −1 + 6ε − 2ε²; 16 − θ = 12 + 6ε − 2ε².
theorem L4a_coords : inEps pi2 1 (-1) 0 && inEps pi11a (-1) 2 0 && inEps pi11b 2 0 1 && inEps pi13a 1 (-2) 2
    && inEps pi13b (-1) 6 (-2) && inEps sixteenMinusTheta 12 6 (-2) = true := by decide
/-- g = X³ − X² + X + 1, the characteristic polynomial of ε. -/
def gAt (r : Int) : Int := r ^ 3 - r ^ 2 + r + 1
def resid (u v w r p : Int) : Int := (u + v * r + w * r ^ 2) % p
-- L4b [PROVED] the roots of g modulo 2, 11, 13, with multiplicity read from g′ = 3X² − 2X + 1:
--   mod 2: only 1, with g′(1) ≡ 0 (triple: g ≡ (X+1)³);  mod 11: 3 (double, g′ ≡ 0) and 6 (simple);
--   mod 13: only 11 (simple), so the other factor is an irreducible quadratic.
theorem L4b_roots :
    ((List.range 2).filter (fun r : Nat => gAt (r : Int) % 2 == 0)) = ([1] : List Nat) ∧
    ((List.range 11).filter (fun r : Nat => gAt (r : Int) % 11 == 0)) = ([3, 6] : List Nat) ∧
    ((List.range 13).filter (fun r : Nat => gAt (r : Int) % 13 == 0)) = ([11] : List Nat) ∧
    (3 * 1 ^ 2 - 2 * 1 + 1 : Int) % 2 = 0 ∧ (3 * 3 ^ 2 - 2 * 3 + 1 : Int) % 11 = 0 ∧
    (3 * 6 ^ 2 - 2 * 6 + 1 : Int) % 11 ≠ 0 ∧ (3 * 11 ^ 2 - 2 * 11 + 1 : Int) % 13 ≠ 0 ∧ gAt 1 % 4 ≠ 0 := by decide
-- L4c [PROVED] which generator vanishes at which root: π₂ at ε ≡ 1 (mod 2); π₁₁ᵦ at ε ≡ 3 and π₁₁ₐ at ε ≡ 6
-- (mod 11); π₁₃ₐ at ε ≡ 11 (mod 13). So 𝔭₁₁ₐ ↔ (11, ε − 6), 𝔭₁₁ᵦ ↔ (11, ε − 3), 𝔭₁₃ₐ ↔ (13, ε − 11).
theorem L4c_vanish : resid 1 (-1) 0 1 2 = 0 ∧ resid 2 0 1 3 11 = 0 ∧ resid (-1) 2 0 6 11 = 0 ∧
    resid 1 (-2) 2 11 13 = 0 ∧ resid (-1) 2 0 3 11 ≠ 0 ∧ resid 2 0 1 6 11 ≠ 0 := by decide
-- L4d [PROVED] residues of θ and of 16 − θ: θ ≡ 7 at 𝔭₁₁ₐ and θ ≡ 11 at 𝔭₁₃ₐ. ι₀(16 − θ) ≡ 9 at 𝔭₁₁ₐ, a square
-- mod 11, and ι₀(16 − θ) ≡ 5 at 𝔭₁₃ₐ, a nonsquare mod 13. (House: BSD_SchaeferACoreSigned.lean:30–32.)
theorem L4d_residues : resid 4 (-6) 2 6 11 = 7 ∧ resid 4 (-6) 2 11 13 = 11 ∧
    resid 12 6 (-2) 6 11 = 9 ∧ resid 12 6 (-2) 11 13 = 5 ∧
    (List.range 11).any (fun s => (s * s : Int) % 11 == 9) = true ∧
    (List.range 13).all (fun s => (s * s : Int) % 13 != 5) = true := by decide
-- L4e [CITED, not recounted] the unit-part residues 8 (for π₁₁ᵦ) and 3 (for −π₁₁ᵦ) at 𝔭₁₁ᵦ
-- (BSD_SchaeferBplusG1.lean:317–320). They depend on the house's pinned-uniformizer normalization, which Brick 2
-- does not restate; carried for Brick 3.

/-! ## L5 — the two square identities -/
-- L5a [PROVED] 16 − θ = (θ − 3)·w², w = Elt(2/13, −4/13, 3/52), N(w) = 4 (house: F2Assembly.lean:206).
theorem L5a_sixteen : same sixteenMinusTheta (mul thetaMinusThree (mul w16 w16)) = true ∧ normIs w16 4 = true := by
  decide
-- L5b [PROVED] f′(θ) = (−1)·π₁₁ᵦ·π₁₃ᵦ·w′², N(w′) = 16, N(f′(θ)) = 475904 = −disc f
-- (house: BplusBetaE2.lean:37–54, BplusBetaDiscrEval.lean:28). Observed here, and also PROVED: w′ = 2·π₂.
theorem L5b_fprime : same fprime (neg (mul pi11b (mul pi13b (mul wf wf)))) = true ∧ normIs wf 16 = true ∧
    normIs fprime 475904 = true ∧ same wf (mul (ofInt 2) pi2) = true := by decide

/-! ## Non-vacuity: the counter can say no -/
-- N1 [PROVED] wrong values are rejected: N(π₂) ≠ 3, N(ε) ≠ 1, 2 ≠ ε·π₂³ (the sign matters), 1/2 is not integral,
-- and 16 − θ ≠ (θ − 3)·w (the square matters).
theorem N1_counter_says_no : (normIs pi2 3, normIs eps 1, same (ofInt 2) (mul eps (mul pi2 (mul pi2 pi2))),
    integral ⟨1, 0, 0, 2⟩, same sixteenMinusTheta (mul thetaMinusThree w16)) = (false, false, false, false, false) := by
  decide

end StewardBSD
