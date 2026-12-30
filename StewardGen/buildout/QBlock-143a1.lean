/-!
# Q block — Steward Local 143a1 (Brick B Q amendment)

Q is the conductor of the symmetric-square motive L(Sym² f, s) (DERIVATION.md §D3;
StewardGen/q-sources/DERIVATION-D3.txt). It factors over the curve's bad primes,
Q = ∏ p^e, where e is the Sym² conductor exponent at p:

* e = 2 at a multiplicative (Steinberg) prime: the rule cited to DERIVATION.md:99,
  "exponent 2 per Steinberg prime, a(St₃) = 2";
* e at an additive prime: a CITED local input (q-sources/README.md, the amendment's
  source table; PARI `lfunsympow` method, the §D3 pattern).

`localData` below is the curve's bad-prime records. Every record carries its citation:
the D5.html record line (kind, Tamagawa c), the conductor exponent f (from D5.html at an
additive prime; v_p of the banked N at a multiplicative prime), and e. The emitter parsed
them from those files at emission. Banked N = 143 (D5.html:6022). Banked Q = 20449
(D5.html:6024, MEASURED there).

**Typing.** `qComputed` is COMPUTED in Lean from the cited local inputs: a product over
`localData`, not a literal. `q_computed_eq` shows that the computation reproduces the banked
Q. Every bad prime is multiplicative, so this Q is DERIVED from the banked N and the cited Steinberg rule, and q_computed_eq (with q_computed_eq_N_sq) is an independent check of the banked value.

**Open socket, verbatim.** Deriving the additive exponents from first principles
(Tate/Kodaira type → Sym² exponent) inside Lean is a named open socket, not part of this
amendment. No finiteness claim.
-/

/-- Reduction kind at a bad prime. -/
inductive RedKind where
  | multiplicative
  | additive
  deriving DecidableEq, Repr

/-- One bad-prime record: the prime, its reduction kind, the conductor exponent f, the
Tamagawa number c (as banked in the D5 record), the Sym² conductor exponent e, and the
record's citation. -/
structure LocalRec where
  p : Nat
  kind : RedKind
  f : Nat
  c : Nat
  e : Nat
  cite : String
  deriving DecidableEq, Repr

/-- The bad-prime records of 143a1 (citations in each record). -/
def localData : List LocalRec := [
  ⟨11, RedKind.multiplicative, 1, 1, 2,
    "D5.html:6023 (11 multiplicative, c = 1); f = v_11(N) = 1, N = 143 (D5.html:6022); e = 2, Steinberg rule (calculator/cm-finder/l12-build/DERIVATION.md:99; StewardGen/q-sources/README.md:33)"⟩,
  ⟨13, RedKind.multiplicative, 1, 2, 2,
    "D5.html:6023 (13 multiplicative, c = 2); f = v_13(N) = 1, N = 143 (D5.html:6022); e = 2, Steinberg rule (calculator/cm-finder/l12-build/DERIVATION.md:99; StewardGen/q-sources/README.md:33)"⟩
]

/-- Q, computed: the product of p^e over the bad-prime records. -/
def qComputed : Nat := localData.foldr (fun r acc => r.p ^ r.e * acc) 1

/-- The conductor N recomputed from the records: the product of p^f. -/
def nComputed : Nat := localData.foldr (fun r acc => r.p ^ r.f * acc) 1

/-- The computation reproduces the banked Q (D5.html:6024). -/
theorem q_computed_eq : qComputed = 20449 := by
  decide +kernel

/-- The records' conductor exponents reproduce the banked N (D5.html:6022). -/
theorem n_computed_eq : nComputed = 143 := by
  decide +kernel

/-- The multiplicative (Steinberg) rule, over the list: every multiplicative record has e = 2. -/
theorem mult_rule : localData.all (fun r => r.kind != RedKind.multiplicative || r.e == 2) = true := by
  decide +kernel

/-- Every record carries a citation. -/
theorem cited : localData.all (fun r => r.cite != "") = true := by
  decide +kernel

/-- Semistable: Q = N². -/
theorem q_computed_eq_N_sq : qComputed = 143 ^ 2 := by
  decide +kernel
