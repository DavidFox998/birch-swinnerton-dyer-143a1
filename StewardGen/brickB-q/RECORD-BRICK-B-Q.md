# RECORD — Brick B amendment: Q computed in Lean, builder Claude, 2026-12-29

**Order.** COMMAND-STEWARD-BRICK-B-Q-2026-12-29.md (Drive id 1JYz8UK5OqdsaKxYXCEd0mYZxwUrXwoA4), sha256
`b596dd31550f5b39a7d2ba92fd9989c743f2e7601e9b64d018330221a7e1caed`. This matches the order's published `b596dd31…`.

**Source.**
- Branch `steward-count-bsd` at the order's head `51385340980c5dc16747006b4d07b3e0229b0f2f`, which adds
  `StewardGen/q-sources/`. The README was read first, as the order directs.
- PINS-BRICK-B-Q was written **before** any amendment code (sha256 `7836a4a9…e17b`).

**Provenance finding (flag, not a hold).** `q-sources/README.md` cites `D5.html` as sha256 `aa7626ff…`. No version of
`D5.html` on this branch has that hash. The file has had one version since the pin commit `138c826`: sha256
`370aff7ec640c41c7c262c52f32ab11d2566e9e4e5e4804dab0a89e19fc00998`. The staged `D5-CURVE-RECORDS.txt` was checked and
is a **verbatim substring of the repo's D5.html, starting at line 5974**. So the content is right and only the
README's cited hash is not. The amendment reads the repo file. The README's DERIVATION.md hash (`2d2ec5f3…`) is
correct.

**Delivered (StewardGen/).**
- `emit_local.py` (sha256 `942d6a694a591ff2e7c2d656a16429ff487e41f02a6cbcd0b5209856ac177a87`). Only the Q block, its
  inputs and the wording that names them changed.
- `gate_runner.py` (sha256 `6bef499dbd9290969611c520860434e043270abf0eac79d27e03a37bd68371b0`), with the new Q stage
  for `v2-local`.
- `brickB-q/`, the validation evidence.

**The a_p layer is untouched.** A re-emitted 143a1 tree differs from the Brick B emission in QBlock, Ledger (custody
wording), README, LOCAL-DATA.json, AxiomCheck and EMISSION only. **Zero** APrime, Bundle, Verify or Recount files
differ.

## The amended QBlock

The records are **parsed from the repo at emission, never typed in.**
- The curve's `D5.html` record gives the reduction kind, the Tamagawa c, f at additive primes, the banked N and the
  banked Q.
- f at a multiplicative prime is v_p of the banked N.
- e comes from `q-sources/README.md`'s table. e = 2 at multiplicative primes is checked against the Steinberg rule,
  re-read at DERIVATION.md:99.

The emitter HOLDs unless:
- ∏ p^f = N;
- ∏ p^e = the banked Q;
- the D5 bad primes equal the ledger header's;
- the table agrees with the Steinberg rule.

| curve | localData (p, kind, f, c, e) | qComputed | theorems |
|---|---|---|---|
| 143a1 | (11, mult, 1, 1, 2), (13, mult, 1, 2, 2) | 20449 | q_computed_eq, n_computed_eq (143), **q_computed_eq_N_sq (143²)**, mult_rule, cited |
| 11a1 | (11, mult, 1, 5, 2) | 121 | the same, N² = 11² |
| 37a1 | (37, mult, 1, 1, 2) | 1369 | the same, N² = 37² |
| 389a1 | (389, mult, 1, 1, 2) | 151321 | the same, N² = 389² |
| 27a1 | (3, additive, 3, 3, 4) | 81 | q_computed_eq, n_computed_eq (27), mult_rule, cited |
| 32a1 | (2, additive, 5, 4, 6) | 64 | the same (N = 32) |
| 36a1 | (2, additive, 2, 3, 2), (3, additive, 2, 2, 2) | 36 | the same (N = 36) |

- `qComputed := localData.foldr (fun r acc => r.p ^ r.e * acc) 1`: a definition, not a literal.
- `nComputed` is the same product over f. **`n_computed_eq` is an addition beyond the order:** it checks the cited
  conductor exponents against the banked N.
- Every record's `cite` names its D5.html line, the source of f, and the source of e (the Steinberg rule, or a CITED
  local input at q-sources/README.md).

**Typing (stated in each QBlock header).**
- `qComputed` is COMPUTED in Lean from cited local inputs.
- **Semistable curves (143a1, 11a1, 37a1, 389a1):** Q is derived from the banked N and the cited Steinberg rule, so
  `q_computed_eq` is an independent check of the banked Q.
- **Additive curves (27a1, 32a1, 36a1):** the exponents are the ones the banked Q factors into (the README says so).
  So `q_computed_eq` there checks that the cited inputs are consistent with each other and with N; **it is not an
  independent derivation of Q.**
- The additive exponents remain CITED inputs.

**Open socket, verbatim:** deriving the additive exponents from first principles (Tate/Kodaira type → Sym² exponent)
inside Lean. Kodaira types are not recorded in the local data.

## Validation (this machine: 8 GB, 2 cores, Lean 4.36.0)

**1. All seven local trees re-emitted, and every QBlock built here** (QBLOCK-BUILDS.txt). All exit 0, 0.24–0.35 s in
Lean, peak ≤ 0.81 GB. `#print axioms`:
- `q_computed_eq`, `n_computed_eq`, `mult_rule` and `q_computed_eq_N_sq`: **no axioms**;
- `cited`: the trio (String equality).

**Every curve's `q_computed_eq` closes.**

**2. Runner on all seven** (`--modules <QBlock>`, SCOPE: PARTIAL; GATE-REPORT-Q-*.md). **Findings 0 on every
curve.**
- identity match; re-emission identical;
- QBlock builds; Q theorems in the audit **5/5** (semistable) or **4/4** (additive), printed and trio-only or less;
- the Q stage re-derives every record from the cited sources and finds agreement;
- the ledger stage still agrees on every entry (1,223/1,223, or 1,222/1,222 for 37a1 and 389a1).

**3. Determinism.** The 11a1 local tree emitted twice is identical: tree hash
`b4c3efa349701fbe2c00f1460fee9cb4df2922444a1e311eaef393b0cea655bd`.

**4. Planted controls on 27a1, each caught and named** (CONTROL-*.patch; EMISSION.txt rewritten to match):

| control | caught as |
|---|---|
| wrong additive exponent (e at 3: 4 → 3) | kernel fails **in theorem q_computed_eq**; Q stage: `record p = 3 is (3, 'additive', 3, 3, 3); the cited sources give (kind additive, f 3, c 3, e 4)` |
| qComputed written as the literal 81 | the build **passes**, since the literal makes the theorems trivially true; the Q stage names it: `qComputed is not a computation over localData (body: 81)` |
| a record missing its citation | kernel fails **in theorem cited**; Q stage: `localData record p = 3 carries no citation` |
| banked-Q mismatch (q_computed_eq states 82) | kernel fails in q_computed_eq; Q stage: `q_computed_eq states 82; the banked value is 81 (D5.html:6033)` |

**5. No regression.** The v1 ref143 and v2 37a1-top reports differ from their committed versions only in the
runner-hash line (and, for v1, the emitter-hash line).

## Claims, at their type

- **Q** is COMPUTED in Lean from cited local inputs, on all seven curves.
  - On the four semistable curves this derives the banked Q from N and the Steinberg rule.
  - On the three additive curves it checks the consistency of the cited inputs only.
- **The additive Sym² exponents stay CITED.**
- **The full local trees re-run on Talitha's fleet under the runner, and her gate closes the amendment.**

**Carried from Brick B, unchanged:** the trace-convention ruling (a_p = p − #affine) awaits Talitha.

**Open socket:** the additive exponents from first principles.

**Fences.** No finiteness claim. Nothing is minted or sent. Main is not touched.
