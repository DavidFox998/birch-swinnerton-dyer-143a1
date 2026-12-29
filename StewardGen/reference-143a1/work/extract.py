#!/usr/bin/env python3
"""Extract (prime, affine count) pairs from clones/143 @ 58564c4 card statements.
Read-only: uses `git grep` at the pinned ref. Statements only, never comments."""
import json, re, subprocess, sys
from collections import Counter

REPO = "/home/hatch/workspace/bsd-consolidation/clones/143"
REF = "58564c48a02540ac58e424b56428b80243d853b7"
PAT = re.compile(r"theorem\s+(BSD_E143_card_p(\d+))\s*:\s*\(E143_Finset\s+(\d+)\)\.card\s*=\s*(\d+)")

out = subprocess.run(["git", "-C", REPO, "grep", "-h", "-E",
                      r"theorem BSD_E143_card_p[0-9]+ : \(E143_Finset [0-9]+\)\.card = [0-9]+",
                      REF, "--", "*.lean"],
                     capture_output=True, text=True)
lines = [l for l in out.stdout.splitlines() if l.strip()]
# git grep -h loses filenames; rerun with filenames
out2 = subprocess.run(["git", "-C", REPO, "grep", "-n", "-E",
                       r"theorem BSD_E143_card_p[0-9]+ : \(E143_Finset [0-9]+\)\.card = [0-9]+",
                       REF, "--", "*.lean"],
                      capture_output=True, text=True)
entries, bad = [], []
for l in out2.stdout.splitlines():
    # format: REF:path:lineno:content  (ref prefix when rev given)
    parts = l.split(":", 3)
    if len(parts) < 4:
        bad.append(l); continue
    path, content = parts[1], parts[3]
    m = PAT.search(content)
    if not m:
        bad.append(l); continue
    name, pname, pf, val = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4))
    if pname != pf:
        bad.append("NAME/FINSET PRIME MISMATCH: " + l); continue
    entries.append({"p": pf, "count": val, "module": path, "name": name})

entries.sort(key=lambda e: e["p"])
ps = Counter(e["p"] for e in entries)
dups = {p: c for p, c in ps.items() if c > 1}
print(f"matched lines (-h): {len(lines)}")
print(f"entries extracted: {len(entries)}; unparsed/anomalies: {len(bad)}")
print(f"distinct primes: {len(ps)}; duplicate primes: {dups}")
print(f"files carrying entries: {len(set(e['module'] for e in entries))}")
print(f"p range: {entries[0]['p']} .. {entries[-1]['p']}")
for b in bad[:10]: print("BAD:", b)
json.dump(entries, open("/home/hatch/workspace/bsd-consolidation/steward-hasse-143a1/work/entries.json", "w"), indent=1)
