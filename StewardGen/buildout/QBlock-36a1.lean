/-!
# Q block — Steward Local 36a1 (Brick B Q amendment)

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
them from those files at emission. Banked N = 36 (D5.html:6098). Banked Q = 36
(D5.html:6100, MEASURED there).

**Typing.** `qComputed` is COMPUTED in Lean from the cited local inputs: a product over
`localData`, not a literal. `q_computed_eq` shows that the computation reproduces the banked
Q. Here the additive exponents are the ones the banked Q factors into (q-sources/README.md says so), so q_computed_eq checks that the cited inputs are consistent with each other and with N (n_computed_eq). It is not an independent derivation of Q; that is the open socket below.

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

/-- The bad-prime records of 36a1 (citations in each record). -/
def localData : List LocalRec := [
  ⟨2, RedKind.additive, 2, 3, 2,
    "D5.html:6099 (2 additive, c = 3); f = 2 (D5.html:6099); e = 2, CITED local input (StewardGen/q-sources/README.md:39, PARI lfunsympow method per DERIVATION section D3)"⟩,
  ⟨3, RedKind.additive, 2, 2, 2,
    "D5.html:6099 (3 additive, c = 2); f = 2 (D5.html:6099); e = 2, CITED local input (StewardGen/q-sources/README.md:39, PARI lfunsympow method per DERIVATION section D3)"⟩
]

/-- Q, computed: the product of p^e over the bad-prime records. -/
def qComputed : Nat := localData.foldr (fun r acc => r.p ^ r.e * acc) 1

/-- The conductor N recomputed from the records: the product of p^f. -/
def nComputed : Nat := localData.foldr (fun r acc => r.p ^ r.f * acc) 1

/-- The computation reproduces the banked Q (D5.html:6100). -/
theorem q_computed_eq : qComputed = 36 := by
  decide +kernel

/-- The records' conductor exponents reproduce the banked N (D5.html:6098). -/
theorem n_computed_eq : nComputed = 36 := by
  decide +kernel

/-- The multiplicative (Steinberg) rule, over the list: every multiplicative record has e = 2. -/
theorem mult_rule : localData.all (fun r => r.kind != RedKind.multiplicative || r.e == 2) = true := by
  decide +kernel

/-- Every record carries a citation. -/
theorem cited : localData.all (fun r => r.cite != "") = true := by
  decide +kernel
