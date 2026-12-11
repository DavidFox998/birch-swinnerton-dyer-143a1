# L12 — D1/D2/D3 derivation (fired 2026-11-29, per L12-BUILD-PLAN)

Status: derivations complete; gates G0/G1 reported separately.
**Finding up front:** Step 6's Euler product is the motive Euler
product evaluated at **s = 3**, mislabeled "L(Sym²f, 2)", and all
three of its candidate bad-prime factors are wrong. The derived
Steinberg factor (D2) is none of the three; it is confirmed by an
independent anchor (PARI `lfunsympow`). Details in D2. The AFE
target of the plan (motive L(Sym²f, 2), Q = 20449) is unaffected.

## D1 — κ = 143/(8π³), by Rankin–Selberg unfolding

House convention (Step 5): ⟨f,f⟩ = ∫_{Γ₀(143)\ℍ} |f(z)|² y² dμ(z),
the Petersson norm in the degree identity
deg φ = c₀²(2π)²⟨f,f⟩/area(Λ).

Unfolding against the Γ₀(143) Eisenstein series at ∞
(Res_{s=1} E_∞ = 1/vol, vol = (π/3)·[SL₂(ℤ):Γ₀(143)] = (π/3)·168
= 56π):

  ∫ |f|² y² E_∞(z,s) dμ = (4π)^{−(s+1)} Γ(s+1) D(s+1),
  D(w) := Σ_{n≥1} |a_n|² n^{−w},

so Res_{w=2} D gives ⟨f,f⟩ = (56π/(4π)²)·Res D = (7/(2π))·Res D.

Euler factorization of D — the step that carries the constant:
at a good prime, with a_{p^k} = U_k (Chebyshev in α, β),

  Σ_k |a_{p^k}|² X^k = (1 + pX) · [(1−α²X)(1−pX)(1−β²X)]^{−1},

the numerator (1 + pX) being what a naive f×f̄ factor drops.
Against ζ_p(w−1)·L_p(Sym²f, w) = [(1−α²X)(1−pX)²(1−β²X)]^{−1}
(X = p^{−w}), the ratio at good p is

  (1 + p^{1−w})(1 − p^{1−w}) = 1 − p^{2−2w}  →(w=2)  1 − p^{−2},

whose product over good primes is 1/ζ(2) = 6/π² (bad primes
separated). At a bad prime, D_p = (1−p^{−w})^{−1} (a_{p^k} = a_p^k),
ratio (1 − p^{1−w}) →(w=2) (1 − p^{−1}); measured against the
good-prime pattern the bad-prime correction is
(1−p^{−1})/(1−p^{−2}) = (1 + p^{−1})^{−1}, with product over
{11, 13} equal to (11/12)(13/14) = 143/168. Hence

  Res_{w=2} D = L(Sym²f, 2) · (6/π²) · (143/168),
  ⟨f,f⟩ = (7/(2π)) · (6/π²) · (143/168) · L(Sym²f, 2)
        = [143/(8π³)] · L(Sym²f, 2).

**κ = 143/(8π³) ≈ 0.5764964.** (The collapse of
(7/(2π))·(6/π²)·(143/168) to N/(8π³) at N = 143 is the
index ψ(143) = 168 meeting ζ(2) = π²/6 — a structural check,
not a fit.) Anchor: PARI `lfunsympow` gives
L(Sym²f, 2) = 0.697902232380470, and κ·L = 0.402338… against the
house ⟨f,f⟩ = 0.40233796958043127366 (G1 script recomputes the
comparison at 60 digits).

## D2 — Steinberg factor at 11 and 13: L_p(Sym²f, s) = (1 − p^{−s})^{−1}

a_11 = a_13 = −1 (PIN table; PARI `ellap` agrees) — nonsplit
multiplicative reduction, π_p = St₂ ⊗ χ_p. On the Weil–Deligne
side, Sym²(Sp(2)) = Sp(3), and the L-factor reads ker N: on
Sym²V (Frobenius eigenvalues {a_p², a_p²p, a_p²p²} = {1, p, p²}
on the graded pieces, monodromy N of rank 1 on V acting as a
derivation), ker N is the line spanned by e₁², Frobenius
eigenvalue a_p² = 1. Therefore

  L_p(Sym²f, s) = (1 − p^{−s})^{−1},  p ∈ {11, 13}.

**Step 6 defect, stated plainly.** Step 6's local factors
[(1 − (a_p²−2p)p⁻³ + p⁻⁴)(1 − p⁻²)]^{−1} are the motive factors
at s = 3 (quad term (a²−2p)p^{−s} and middle (1 − p^{1−s}) both
force s = 3), not s = 2; and its three candidate bad factors —
[(1−p⁻¹)(1−p⁻²)(1−p⁻³)]^{−1}, [(1−p⁻²)(1−p⁻³)]^{−1},
[(1−p⁻¹)(1−p⁻²)]^{−1} — are respectively the full semisimplified
factor, a two-piece factor, and a two-piece factor. None equals
the derived (1 − p^{−s})^{−1}. Per the fire order, the selection
is made by this derivation, not by testing the three.

Independent confirmation at Step 6's own point: Step 6's good
product × the derived bad factors at s = 3 is
0.770662024311194 × (1−11⁻³)⁻¹(1−13⁻³)⁻¹ = 0.7715926…, and PARI
`lfunsympow` gives L(Sym²f, 3) = 0.771592463262984 — agreement
≈ 2e-7 relative, inside Step 6's own tail uncertainty. The
derived factor is right; Step 6's candidate list was not.

Consequence for G1: G1 as literally specified (κ × a Step-6 S
value) mixes the s = 3 product with the s = 2 constant and
cannot pass — the three products give κ·S off from ⟨f,f⟩ by
33.7% / 33.6% / 12.1%. The gate's purpose — kill a wrong
derivation cheaply — is served by the corrected product: the
motive Euler product at s = 2 over the same PIN table with the
derived bad factors (1−p⁻²)⁻¹. That is what the G1 script
evaluates as the operative gate, with the as-written form
reported alongside for the record.

## D3 — AFE data

- Object: motive L(Sym²f, s) at s = 2; Λ(s) = Q^{s/2} Γ_∞(s)
  L(Sym²f, s) = ε Λ(3 − s), center 3/2, dual point s = 1.
- Conductor Q = 20449 = 11²·13² (exponent 2 per Steinberg prime,
  a(St₃) = 2). Confirmed independently: PARI `lfunparams` for
  `lfunsympow(E, 2)` returns conductor 20449.
- Root number ε = +1 (as scoped; Sym² of a trivial-character
  form; consistent with the PARI lfun data).
- Γ_∞: archimedean factor of the motive Sym² (Hodge weights
  {0, 1, 2}); PARI's lfun data gives Γ-shifts [0, 0, 1], i.e.
  Γ_ℝ(s)² Γ_ℝ(s+1) up to the standard π powers — the AFE kernel
  is built from exactly this factor and is subjected to gates
  G2/G3, which fail loudly on a wrong Γ.
- Coefficients: A(p) = a_p² − p at good p (Satake {α², p, β²}),
  Hecke recursion for A(p^k), A(p^k) = 1 at p ∈ {11, 13}
  (from (1 − p^{−s})^{−1}); a_p exact from PARI `ellap`,
  gated against the PIN table by G0.
- Π push-through (verdict stage): Π = C·area(Λ) /
  (B·(2π)²·c₀²·⟨f,f⟩), ⟨f,f⟩ = κ·L(Sym²f, 2), κ = 143/(8π³)
  exact; C, B, area(Λ) as certified/cited in Step 5. Relative
  errors add across the chain; the plan's budget stands.
