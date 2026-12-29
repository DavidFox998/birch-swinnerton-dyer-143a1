#!/usr/bin/env python3
"""Generate chunk modules + CrossCheck + Verify from work/ledger.json.
Architecture (forced by measurement): one kernel decide per prime, never
one decide over a whole list — a single `all` decide over a band was
OOM-killed (kernel cache grows across the computation). Chunks of <=16
entries assemble their per-prime theorems into an `all` theorem by
membership cases; Verify assembles chunks by List.all_append."""
import json

ROOT = "/home/hatch/workspace/bsd-consolidation/steward-hasse-143a1"
led = json.load(open(f"{ROOT}/work/ledger.json"))
SIZE = 16
chunks = [led[i:i + SIZE] for i in range(0, len(led), SIZE)]
NC = len(chunks)
OPTS = "set_option maxHeartbeats 0 in\nset_option maxRecDepth 1048576 in\n"

def lit(e):
    return '⟨%d, %d, "%s", "%s"⟩' % (e["p"], e["count"], e["module"], e["name"])

for i, ch in enumerate(chunks, 1):
    nm = f"Chunk{i:02d}"
    L = ["import StewardHasse143a1.Ledger", "import StewardHasse143a1.Recount", ""]
    L.append(f"/-- Chunk {i:02d} of the ledger: {len(ch)} entries, primes "
             f"{ch[0]['p']} .. {ch[-1]['p']}. -/")
    L.append(f"def chunk{i:02d} : List Entry := [")
    L.append(",\n".join("  " + lit(e) for e in ch))
    L.append("]")
    L.append("")
    for e in ch:
        L.append(OPTS.rstrip())
        L.append(f"theorem chunk{i:02d}_p{e['p']} : decide (recount {e['p']} = {e['count']}) = true := by")
        L.append("  decide +kernel")
        L.append("")
    L.append(OPTS.rstrip())
    L.append(f"theorem chunk{i:02d}_recount : chunk{i:02d}.all (fun e => decide (recount e.p = e.count)) = true := by")
    L.append("  rw [List.all_eq_true]")
    L.append("  intro e he")
    L.append(f"  simp only [chunk{i:02d}, List.mem_cons, List.not_mem_nil, or_false] at he")
    L.append("  rcases he with " + " | ".join(["rfl"] * len(ch)))
    for e in ch:
        L.append(f"  · exact chunk{i:02d}_p{e['p']}")
    L.append("")
    open(f"{ROOT}/StewardHasse143a1/{nm}.lean", "w").write("\n".join(L))
    print(f"chunk{i:02d}: {len(ch)} entries, p {ch[0]['p']}..{ch[-1]['p']}, sum p = {sum(e['p'] for e in ch):,}")

small = [e for e in led if e["p"] <= 200]
L = ["import StewardHasse143a1.Ledger", "import StewardHasse143a1.Recount", ""]
L.append("/-- The cross-check list: every ledger entry at a prime ≤ 200. -/")
L.append("def xcheckList : List Entry := [")
L.append(",\n".join("  " + lit(e) for e in small))
L.append("]")
L.append("")
for e in small:
    L.append(OPTS.rstrip())
    L.append(f"theorem xcheck_p{e['p']} : decide (brute {e['p']} = recount {e['p']}) = true := by")
    L.append("  decide +kernel")
    L.append("")
L.append(OPTS.rstrip())
L.append("theorem recount_eq_brute_small : xcheckList.all (fun e => decide (brute e.p = recount e.p)) = true := by")
L.append("  rw [List.all_eq_true]")
L.append("  intro e he")
L.append("  simp only [xcheckList, List.mem_cons, List.not_mem_nil, or_false] at he")
L.append("  rcases he with " + " | ".join(["rfl"] * len(small)))
for e in small:
    L.append(f"  · exact xcheck_p{e['p']}")
L.append("")
L.append(OPTS.rstrip())
L.append("theorem brute_499 : brute 499 = recount 499 := by decide +kernel")
L.append("")
open(f"{ROOT}/StewardHasse143a1/CrossCheck.lean", "w").write("\n".join(L))
print(f"crosscheck: {len(small)} primes <= 200")

chunk_defs = " ++ ".join(f"chunk{i:02d}" for i in range(1, NC + 1))
chunk_thms = ", ".join(f"chunk{i:02d}_recount" for i in range(1, NC + 1))
chunk_imports = "\n".join(f"import StewardHasse143a1.Chunk{i:02d}" for i in range(1, NC + 1))
verify = f'''import StewardHasse143a1.Ledger
import StewardHasse143a1.Recount
{chunk_imports}
import StewardHasse143a1.CrossCheck

/-!
# Verification — Steward Hasse 143a1

The master recount theorem. `ledger` is the concatenation of the chunk
lists; `ledger_recount` is assembled from the chunk theorems by
`List.all_append` (no second kernel pass over the entries), and
`ledger_length` pins the entry count. The enumeration cross-checks
(fast recount = direct enumeration on the small primes) live in
CrossCheck.lean.
-/

/-- The full ledger: the chunks concatenated, in prime order. -/
def ledger : List Entry :=
  {chunk_defs}

/-- The ledger holds exactly 1,223 entries. -/
theorem ledger_length : ledger.length = 1223 := by decide +kernel

/-- The master recount theorem: the recount agrees with every ledger entry. -/
theorem ledger_recount : ledger.all (fun e => decide (recount e.p = e.count)) = true := by
  simp only [ledger, List.all_append, {chunk_thms}, Bool.and_true]

/-- The master theorem in ∀ form: any entry of the ledger recounts to its count. -/
theorem ledger_recount_all (e : Entry) (he : e ∈ ledger) : recount e.p = e.count :=
  of_decide_eq_true (List.all_eq_true.mp ledger_recount e he)
'''
open(f"{ROOT}/StewardHasse143a1/Verify.lean", "w").write(verify)

root = """import StewardHasse143a1.Recount
import StewardHasse143a1.Curve
import StewardHasse143a1.Ledger
""" + chunk_imports + """
import StewardHasse143a1.CrossCheck
import StewardHasse143a1.Verify
"""
open(f"{ROOT}/StewardHasse143a1.lean", "w").write(root)
print(f"Verify + root written; {NC} chunks")
