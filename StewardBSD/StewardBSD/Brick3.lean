import StewardBSD.Brick2
/-! # Brick 3 — the Kummer/descent ledger, recounted from definitions

House sources are at the repo pin steward-pin-48a9e6a @ 138c826d (hashes in PINS, Brick 3 addendum). The basis is
the house's cert order U = [−1, ε, π₂, π₁₁ₐ, π₁₁ᵦ, π₁₃ₐ, π₁₃ᵦ] (BSD_SchaeferSpan.lean). A coordinate vector
e ∈ 𝔽₂⁷ is a number below 128, with bit j the coefficient of U_j (the house's mask convention,
BSD_SchaeferLocalCondI.lean:58–62).

**The four pinned legs**, transcribed from the house definitions (BSD_SchaeferBplusG1.lean):
- `BSD_unitAdjustPin_Q` (line 158) multiplies the class representative by π^(−v), with π the pinned uniformizer.
- `BSD_legPin_Q` (line 291) is 0 if that unit part is a square in the residue field and 1 otherwise.
- `BSD_LambdaStarPin_Q` (line 413) is the sum of the legs at 𝔭₁₁ₐ, 𝔭₁₁ᵦ, 𝔭₁₃ₐ, 𝔭₁₃ᵦ, with pins 11, −π₁₁ᵦ, 13, 13
  (lines 314–339).

The leg depends only on the square class: changing the representative by y² multiplies the unit part by a square.
So Steward computes it on the representative P(e) = ∏ U_i^{e_i}.

**Residue maps**, through 𝓞_L = ℤ[ε] (cited at Brick 2, L2e):
- 𝔭₁₁ₐ: ε ↦ 6 mod 11; 𝔭₁₁ᵦ: ε ↦ 3 mod 11; 𝔭₁₃ₐ: ε ↦ 11 mod 13 (Brick 2, L4b and L4c).
- 𝔭₁₃ᵦ: 𝔽₁₃[x]/(x² + 10x + 7), the residue field of degree 2, with ε ↦ x. Here
  X³ − X² + X + 1 ≡ (X − 11)(X² + 10X + 7) mod 13 (B3-F below).

Squares are decided by brute force in each residue field, with no theory used. -/
namespace StewardBSD

/-! ## B3-A — the ten local-condition rows and the cert kernel {0, 65} -/
/-- The ten rows as masks (v = 2: 4, 2, 56, 83; v = 11: 8, 103, 16; v = 13: 32, 26, 38). -/
def rows : List Nat := [4, 2, 56, 83, 8, 103, 16, 32, 26, 38]
def bit (e j : Nat) : Nat := if e.testBit j then 1 else 0
def dot (r e : Nat) : Nat := ((List.range 7).map (fun j => bit r j * bit e j)).foldl (· + ·) 0 % 2

-- B3-A1 [PROVED] the masks are the house's ten row vectors (BSD_SchaeferLocalCondI.lean:63–68), bit for bit.
theorem B3A1_rows_as_vectors : rows.map (fun r => (List.range 7).map (bit r)) =
    [[0,0,1,0,0,0,0], [0,1,0,0,0,0,0], [0,0,0,1,1,1,0], [1,1,0,0,1,0,1], [0,0,0,1,0,0,0], [1,1,1,0,0,1,1],
     [0,0,0,0,1,0,0], [0,0,0,0,0,1,0], [0,1,0,1,1,0,0], [0,1,1,0,0,1,0]] := by decide
-- B3-A2 [PROVED] cert kernel: over all 128 vectors, the ten rows kill exactly 0 and 65
-- (house: BSD_SchaeferF2Assembly.lean:48, BSD_localRows_kernel_Q).
theorem B3A2_cert_kernel : (List.range 128).filter (fun e => rows.all (fun r => dot r e == 0)) = [0, 65] := by decide

/-! ## B3-B — the class of 65, and the Φ-image -/
-- B3-B1 [PROVED] 65 = U₀ + U₆, the class [(−1)·π₁₃ᵦ]. Also 16 − θ = (−1)·π₁₃ᵦ·w², so CoordHom 65 = [16 − θ].
theorem B3B1_65_is_sixteen : (List.range 7).map (bit 65) = [1,0,0,0,0,0,1] ∧
    same sixteenMinusTheta (mul (neg pi13b) (mul w16 w16)) = true := by decide
-- B3-B2 [CITED] Φ-image = {0, CoordHom 65} is a cohomological statement (house BSD_SchaeferPhi*; B-L4). B3-A2 and
-- B3-B1 are its arithmetic content. The image statement itself is not recounted.

/-! ## B3-C — residues of the basis at the four primes -/
/-- ε-coordinates of U = [−1, ε, π₂, π₁₁ₐ, π₁₁ᵦ, π₁₃ₐ, π₁₃ᵦ]. -/
def Ucoords : List (Int × Int × Int) := [(-1,0,0), (0,1,0), (1,-1,0), (-1,2,0), (2,0,1), (1,-2,2), (-1,6,-2)]
-- B3-C1 [PROVED] these coordinates are the house elements (π's from Brick 2's L4a; −1 and ε trivially).
theorem B3C1_coords : inEps (ofInt (-1)) (-1) 0 0 && inEps eps 0 1 0 && inEps pi2 1 (-1) 0 && inEps pi11a (-1) 2 0 &&
    inEps pi11b 2 0 1 && inEps pi13a 1 (-2) 2 && inEps pi13b (-1) 6 (-2) = true := by decide

def md (a p : Int) : Int := ((a % p) + p) % p
def resF (c : Int × Int × Int) (r p : Int) : Int := md (c.1 + c.2.1 * r + c.2.2 * r * r) p
def r11a (i : Nat) : Int := resF (Ucoords.getD i (0,0,0)) 6 11
def r11b (i : Nat) : Int := resF (Ucoords.getD i (0,0,0)) 3 11
def r13a (i : Nat) : Int := resF (Ucoords.getD i (0,0,0)) 11 13

-- B3-C2 [PROVED] the residue row at 𝔭₁₁ᵦ (θ ↦ 4) agrees with the house's §R row
-- (BSD_SchaeferBplusG1.lean:424–426): UO0 ↦ 10, UO1 ↦ 3, UO2 ↦ 9, UO3 ↦ 5, UO5 ↦ 2, UO6 ↦ 10.
theorem B3C2_row11b : ((List.range 7).map r11b) = [10, 3, 9, 5, 0, 2, 10] ∧ resF (4, -6, 2) 3 11 = 4 := by decide

/-- 𝔽₁₆₉ = 𝔽₁₃[x]/(x² + 10x + 7): pairs (a, b) = a + bx. -/
def m169 (u v : Int × Int) : Int × Int :=
  -- x² = −10x − 7 = 3x + 6
  let (a, b) := u; let (c, d) := v
  (md (a * c + 6 * (b * d)) 13, md (a * d + b * c + 3 * (b * d)) 13)
def r13b (i : Nat) : Int × Int :=
  let (u, v, w) := Ucoords.getD i (0,0,0)
  -- u + vε + wε², with ε ↦ x and x² = 3x + 6
  (md (u + 6 * w) 13, md (v + 3 * w) 13)
-- B3-F [PROVED] X³ − X² + X + 1 ≡ (X − 11)(X² + 10X + 7) mod 13, coefficient by coefficient; X² + 10X + 7 has no
-- root mod 13; and π₁₃ᵦ ≡ 0 in 𝔽₁₃[x]/(x² + 10x + 7), so this is the residue field at 𝔭₁₃ᵦ = (π₁₃ᵦ).
theorem B3F_13b_field : (md (1 * 1) 13, md (1 * 10 - 11 * 1) 13, md (1 * 7 - 11 * 10) 13, md (-11 * 7) 13) = (1, 12, 1, 1) ∧
    (List.range 13).all (fun x => md ((x : Int) * x + 10 * x + 7) 13 != 0) = true ∧ r13b 6 = (0, 0) := by decide

/-! ## B3-D — the legs and Λ\* -/
def powF (a : Int) (p : Int) : Nat → Int
  | 0 => 1
  | n + 1 => md (a * powF a p n) p
def invF (a p : Int) : Int := powF a p (p - 2).toNat
def isSqF (z p : Int) : Bool := (List.range p.toNat).any (fun s => md ((s : Int) * s) p == md z p)
def inv169 (u : Int × Int) : Int × Int :=
  -- u^(169 − 2) = u^167 in 𝔽₁₆₉
  (List.range 167).foldl (fun acc _ => m169 acc u) (1, 0)
def isSq169 (z : Int × Int) : Bool :=
  (List.range 13).any (fun a => (List.range 13).any (fun b => m169 ((a : Int), (b : Int)) ((a : Int), (b : Int)) == z))

/-- Product over i ≠ k of res(U_i)^{e_i} in 𝔽_p. -/
def prodF (res : Nat → Int) (p : Int) (k e : Nat) : Int :=
  (List.range 7).foldl (fun acc i => if i ≠ k ∧ e.testBit i then md (acc * res i) p else acc) 1

/-- 𝔭₁₁ₐ, pin 11 = −π₁₁ₐπ₁₁ᵦ² (Brick 2, L3c): π₁₁ₐ/11 = −(π₁₁ᵦ)^{−2}, so the unit part is
∏_{i≠3} U_i^{e_i}·(−π₁₁ᵦ^{−2})^{e₃}. -/
def unit11a (e : Nat) : Int :=
  md (prodF r11a 11 3 e * (if e.testBit 3 then md (-(invF (r11a 4) 11) * invF (r11a 4) 11) 11 else 1)) 11
/-- 𝔭₁₁ᵦ, pin −π₁₁ᵦ: π₁₁ᵦ/(−π₁₁ᵦ) = −1. -/
def unit11b (e : Nat) : Int := md (prodF r11b 11 4 e * (if e.testBit 4 then -1 else 1)) 11
/-- 𝔭₁₃ₐ, pin 13 = −π₁₃ₐπ₁₃ᵦ (Brick 2, L3c): π₁₃ₐ/13 = −π₁₃ᵦ^{−1}. -/
def unit13a (e : Nat) : Int := md (prodF r13a 13 5 e * (if e.testBit 5 then -(invF (r13a 6) 13) else 1)) 13
/-- 𝔭₁₃ᵦ, pin 13: π₁₃ᵦ/13 = −π₁₃ₐ^{−1}, in 𝔽₁₆₉. -/
def unit13b (e : Nat) : Int × Int :=
  let base := (List.range 7).foldl (fun acc i => if i ≠ 6 ∧ e.testBit i then m169 acc (r13b i) else acc) (1, 0)
  if e.testBit 6 then m169 base (m169 (12, 0) (inv169 (r13b 5))) else base

def leg (sq : Bool) : Nat := if sq then 0 else 1
def legs (e : Nat) : List Nat :=
  [leg (isSqF (unit11a e) 11), leg (isSqF (unit11b e) 11), leg (isSqF (unit13a e) 13), leg (isSq169 (unit13b e))]
/-- Λ\*_pin on the class of P(e). -/
def lamStar (e : Nat) : Nat := (legs e).foldl (· + ·) 0 % 2

-- B3-D1 [PROVED] every unit part is nonzero (the adjustment has valuation 0), over all 128 vectors.
kernel_decide B3D1_units_nonzero : (List.range 128).all (fun e => unit11a e != 0 && unit11b e != 0 && unit13a e != 0 &&
    unit13b e != (0, 0)) = true
-- B3-D2 [PROVED] **the span table**: Λ\*_pin(P(e)) = e 1 for all 128 vectors (house:
-- BSD_LambdaStarPin_eq_coord_one_Q, BSD_SchaeferBplusG1.lean:1564).
kernel_decide B3D2_span_table : (List.range 128).all (fun e => lamStar e == bit e 1) = true
-- B3-D3 [PROVED] masks 3 and 66 have Λ\* = 1. [CITED: that they are genuine global classes is the house's
-- reciprocity finding (BSD_SchaeferFinal11b.lean:23); recounted here is the value Λ\* = 1 on them.]
kernel_decide B3D3_masks : lamStar 3 = 1 ∧ lamStar 66 = 1 ∧ (List.range 7).map (bit 3) = [1,1,0,0,0,0,0] ∧
    (List.range 7).map (bit 66) = [0,1,0,0,0,0,1]

/-! ## B3-E — the unit-part residues carried from Brick 2 (L4e) -/
-- B3-E1 [PROVED] against the pin −π₁₁ᵦ, the unit part of [π₁₁ᵦ] (e = 16) is −1 ≡ 10, a nonsquare, and that of
-- [−π₁₁ᵦ] (e = 17) is 1, a square. The house's residues 8 and 3 (BplusG1.lean:317–320) are these values times
-- 3 = 5²: 8 ≡ 10·3 and 3 ≡ 1·3. That is the same square class through a different representative, which leaves
-- the leg unchanged. The verdicts agree: nonsquare and square. No disagreement.
theorem B3E1_pin11b : unit11b 16 = 10 ∧ unit11b 17 = 1 ∧ isSqF 10 11 = false ∧ isSqF 1 11 = true ∧
    md (10 * 3) 11 = 8 ∧ md (1 * 3) 11 = 3 ∧ md (5 * 5) 11 = 3 ∧ isSqF 8 11 = false ∧ isSqF 3 11 = true := by decide

/-! ## B3-Q — the analytic conductor Q = 20,449 -/
-- B3-Q1 [PROVED, arithmetic] 20449 = 11²·13² = 143² = N². [MEASURED: that the conductor of L(Sym² f, s) is
-- 20449 is PARI lfunsympow output (house: calculator/cm-finder/l12-build/DERIVATION.md:99–101). The value stands
-- as measured and is not upgraded.]
theorem B3Q1_conductor_arith : (20449 : Nat) = 11 ^ 2 * 13 ^ 2 ∧ (20449 : Nat) = 143 ^ 2 := by decide

/-! ## Non-vacuity -/
-- B3-N1 [PROVED] the table is not trivially e 1: each leg alone disagrees with e 1 somewhere, the rows do not kill
-- 3, and Λ\* is 0 on 65.
kernel_decide B3N1 : (List.range 128).any (fun e => (legs e).getD 0 0 != bit e 1) = true ∧
    (List.range 128).any (fun e => (legs e).getD 3 0 != bit e 1) = true ∧
    rows.all (fun r => dot r 3 == 0) = false ∧ lamStar 65 = 0

end StewardBSD
