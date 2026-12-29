#!/usr/bin/env python3
"""Generate the band modules + Verify.lean from work/ledger.json.
Bands are balanced by sum of primes (kernel cost ~ proportional to p)."""
import json, math, os

ROOT = "/home/hatch/workspace/bsd-consolidation/steward-hasse-143a1"
led = json.load(open(f"{ROOT}/work/ledger.json"))
NB = 24
total = sum(e["p"] for e in led)
target = total / NB
bands, cur, s = [], [], 0
for e in led:
    cur.append(e); s += e["p"]
    if s >= target and len(bands) < NB - 1:
        bands.append(cur); cur, s = [], 0
bands.append(cur)
assert sum(len(b) for b in bands) == len(led) == 1223

def entry_lit(e):
    return '⟨%d, %d, "%s", "%s"⟩' % (e["p"], e["count"], e["module"], e["name"])

for i, b in enumerate(bands, 1):
    name = f"Band{i:02d}"
    lines = []
    lines.append("import StewardHasse143a1.Ledger")
    lines.append("import StewardHasse143a1.Recount")
    lines.append("")
    lines.append(f"/-- Band {i:02d} of the ledger: {len(b)} entries, primes "
                 f"{b[0]['p']} .. {b[-1]['p']} (Σ p = {sum(e['p'] for e in b):,}). -/")
    lines.append(f"def band{i:02d} : List Entry := [")
    lines.append(",\n".join("  " + entry_lit(e) for e in b))
    lines.append("]")
    lines.append("")
    lines.append("set_option maxHeartbeats 0 in")
    lines.append("set_option maxRecDepth 1048576 in")
    lines.append(f"theorem band{i:02d}_recount : band{i:02d}.all (fun e => decide (recount e.p = e.count)) = true := by")
    lines.append("  decide +kernel")
    lines.append("")
    open(f"{ROOT}/StewardHasse143a1/{name}.lean", "w").write("\n".join(lines))
    print(f"band{i:02d}: {len(b)} entries, p {b[0]['p']}..{b[-1]['p']}, sum p = {sum(e['p'] for e in b):,}")

small = [e["p"] for e in led if e["p"] <= 200]
band_defs = " ++ ".join(f"band{i:02d}" for i in range(1, NB + 1))
band_thms = ", ".join(f"band{i:02d}_recount" for i in range(1, NB + 1))
band_imports = "\n".join(f"import StewardHasse143a1.Band{i:02d}" for i in range(1, NB + 1))
verify = f'''import StewardHasse143a1.Ledger
import StewardHasse143a1.Recount
{band_imports}

/-!
# Verification — Steward Hasse 143a1

The master recount theorem and the enumeration cross-checks.
`ledger` is the concatenation of the 24 band lists; `ledger_recount`
is assembled from the band theorems (no second kernel pass over the
entries), and `ledger_length` pins the entry count. The cross-checks
prove the fast recount equal to direct enumeration (`brute`) on every
ledger prime ≤ 200 and at the spot prime 499.
-/

/-- The full ledger: the 24 bands concatenated, in prime order. -/
def ledger : List Entry :=
  {band_defs}

/-- The ledger holds exactly 1,223 entries. -/
theorem ledger_length : ledger.length = 1223 := by decide +kernel

/-- The master recount theorem: the recount agrees with every ledger entry. -/
theorem ledger_recount : ledger.all (fun e => decide (recount e.p = e.count)) = true := by
  simp only [ledger, List.all_append, {band_thms}, Bool.and_true]

/-- The ledger primes ≤ 200: the cross-check range. -/
def smallPrimes : List Nat := {small}

/-- Cross-check: on every ledger prime ≤ 200, the fast recount equals
    direct enumeration of the point set. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem recount_eq_brute_small :
    smallPrimes.all (fun p => decide (brute p = recount p)) = true := by
  decide +kernel

/-- Cross-check at the spot prime 499, by direct enumeration. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem brute_499 : brute 499 = recount 499 := by decide +kernel
'''
open(f"{ROOT}/StewardHasse143a1/Verify.lean", "w").write(verify)

root = """import StewardHasse143a1.Recount
import StewardHasse143a1.Curve
import StewardHasse143a1.Ledger
""" + band_imports + """
import StewardHasse143a1.Verify
"""
open(f"{ROOT}/StewardHasse143a1.lean", "w").write(root)
print("Verify.lean + root written; small primes:", len(small))
