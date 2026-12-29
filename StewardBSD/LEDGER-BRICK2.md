# Steward Count BSD — Brick 2: the descent-data ledger (E = 143a1)

**Custody.** The house tree is pinned in PINS: zip sha256 80e2bf71…df36, head 48a9e6a, LOCAL ONLY. Every line
below cites its house source by file:line at that pin; the file hashes are in PINS. The recount is done in this
tree, which uses Lean 4 v4.12.0 core only and imports nothing from the house and no Mathlib. Each value is
recomputed from the definition of L = ℚ(θ), θ³ − 4θ² − 16θ − 112 = 0, by a kernel-checked integer computation
(`decide`). native_decide appears nowhere.

**Types.** PROVED = checked here exactly. COMPUTED = a finite computation here, whose reading needs theory not
formalized here (named). CITED = a house fact used but not recounted, never upgraded.

**Brick 1 (Hasse primeset) has not landed.** No line here depends on it. When it lands gated, it is keyed in.

| id | object | value as recounted | type | house source (tree @48a9e6a) | steward theorem |
|---|---|---|---|---|---|
| L1a | the cubic | f = X³ − 4X² − 16X − 112 | PROVED | BSD_SchaeferAlgebra.lean:47 | L1a_coeffs |
| L1b | divisors of 112 | {1,2,4,7,8,14,16,28,56,112}, complete | PROVED | — | L1b_divs_complete |
| L1c | no integer root | f(±d) ≠ 0 for every d ∣ 112 | PROVED; irreducibility over ℚ COMPUTED (rational root theorem) | BSD_SchaeferCubic_irreducible_Q | L1c_no_integer_root |
| L1d | disc f | −475904 = −44·104² | PROVED | SUnits.lean:12 (disc L = −44, index 104) | L1d_disc |
| L2a | N(ε) | −1 | PROVED | SUnits.lean:214–219 | L2a_norm_eps |
| L2b | ε integral | char poly X³ − X² + X + 1 | PROVED | — | L2b_eps_integral, L2b_eps_charpoly |
| L2c | w₃ | w₃ = ε² − ε + 1, ε·w₃ = −1 | PROVED | LocalCondI.lean:39–41 | L2c_eps_w3 |
| L2d | θ ∈ ℤ[ε] | θ = 4 − 6ε + 2ε² | PROVED | — | L2d_theta_in_Zeps |
| L2e | disc ℤ[ε] | −44 | PROVED; 𝓞_L = ℤ[ε] CITED (house PARI, disc L = −44) | SUnits.lean:12 | L2e_disc_eps |
| L3a | norms of the generators | N(π₂) = 2, N(π₁₁ₐ) = −11, N(π₁₁ᵦ) = 11, N(π₁₃ₐ) = 13, N(π₁₃ᵦ) = −169 | PROVED | SUnits.lean:233–317 | L3a_norms |
| L3b | generators integral | all five | PROVED | — | L3b_integral |
| L3c | element factorizations | 2 = −ε·π₂³; −11 = π₁₁ₐ·π₁₁ᵦ²; −13 = π₁₃ₐ·π₁₃ᵦ | PROVED | SUnitPrimes.lean:189–191, 874, 890 | L3c_two, L3c_eleven, L3c_thirteen |
| L3d | ideal factorizations | (2) = 𝔭₂³, (11) = 𝔭₁₁ₐ𝔭₁₁ᵦ², (13) = 𝔭₁₃ₐ𝔭₁₃ᵦ, each (π) prime | CITED (ideal theory) | SUnitPrimes.lean:904, 917, 941 | — |
| L4a | coordinates on 1, ε, ε² | π₂ = 1 − ε; π₁₁ₐ = −1 + 2ε; π₁₁ᵦ = 2 + ε²; π₁₃ₐ = 1 − 2ε + 2ε²; π₁₃ᵦ = −1 + 6ε − 2ε²; 16 − θ = 12 + 6ε − 2ε² | PROVED | — | L4a_coords |
| L4b | roots of X³ − X² + X + 1 | mod 2: {1}, triple; mod 11: {3 (double), 6}; mod 13: {11} plus an irreducible quadratic | PROVED (residues via Dedekind on ℤ[ε], with ℤ[ε] = 𝓞_L CITED at L2e) | — | L4b_roots |
| L4c | which generator vanishes where | π₂ at ε≡1 (2); π₁₁ᵦ at ε≡3 and π₁₁ₐ at ε≡6 (11); π₁₃ₐ at ε≡11 (13) | PROVED | SUnitPrimes.lean:726 (ZMod 11 pairing) | L4c_vanish |
| L4d | residues | θ ≡ 7 at 𝔭₁₁ₐ, θ ≡ 11 at 𝔭₁₃ₐ; ι₀(16−θ) ≡ 9 (square mod 11) at 𝔭₁₁ₐ, ≡ 5 (nonsquare mod 13) at 𝔭₁₃ₐ | PROVED | ACoreSigned.lean:30–32 | L4d_residues |
| L4e | unit-part residues at 𝔭₁₁ᵦ | 8 for π₁₁ᵦ, 3 for −π₁₁ᵦ | CITED (pinned-uniformizer normalization; carried to Brick 3) | BplusG1.lean:317–320 | — |
| L5a | (16−θ)/(θ−3) = w² | w = Elt(2/13, −4/13, 3/52), N(w) = 4 | PROVED | F2Assembly.lean:200–227 | L5a_sixteen |
| L5b | f′(θ) factorization | 3θ²−8θ−16 = (−1)·π₁₁ᵦ·π₁₃ᵦ·w′², w′ = Elt(16/13, 7/13, −1/26), N(w′) = 16, N(f′(θ)) = 475904 = −disc f; and w′ = 2π₂ (observed here) | PROVED | BplusBetaE2.lean:35–58; BplusBetaDiscrEval.lean:28 | L5b_fprime |
| N1 | non-vacuity | the counter rejects N(π₂)=3, N(ε)=1, 2 = ε·π₂³, 1/2 integral, 16−θ = (θ−3)·w | PROVED | — | N1_counter_says_no |

**Failures filed: none.** Every recount agreed with the house value it was checked against. One observation, not
a disagreement: the house's w′ for f′(θ) is exactly 2·π₂.

**Fences.** No finiteness claim on BSD and no Sha claim. Nothing in this brick is a statement about the curve's
rank or about Sha; these are field facts only.
