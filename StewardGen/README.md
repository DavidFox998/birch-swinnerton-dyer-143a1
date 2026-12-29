# gen-curves — steward primeset ledgers for the seven-curve build-out

Custody: `ledger_compute.py` computes, for a curve given by ainvs, the
character-sum count of Recount.lean (squared transform
d = (a1*x + a3)^2 + 4*f(x), f = x^3 + a2 x^2 + a4 x + a6), over the same
prime range as Brick 1 (17..9973). Values are COMPUTED by this script;
the Lean kernel decide in each emitted chunk is the verdict on each one.

Validation (2026-12-28, Talitha):
- 143a1 regenerated from ainvs [0,-1,1,-1,-2]: 1,223/1,223 entries
  identical to the Genesis-extracted ledger (work/ledger.json of
  steward-hasse-143a1), 0 differences, 6.6 s.
- Every other curve: character sum vs brute-force pair enumeration
  MATCH at the first three good primes.
- Bad primes inside the range are excluded from the count ledger and
  recorded (they belong to Brick B local data): 37a1 excludes 37
  (1,222 entries), 389a1 excludes 389 (1,222 entries); the other five
  curves' bad primes are all below 17 (1,223 entries each).
- Total: 8,559 entries across seven curves.
