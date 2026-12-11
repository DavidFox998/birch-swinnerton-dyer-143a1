#!/usr/bin/env python3
"""G0: AFE coefficient source (PARI ellap) vs house PIN table.
Every prime <= 8563 must match exactly. Run under descent2 venv."""
import re
from cypari2 import Pari

pari = Pari()
E = pari.ellinit([0, -1, 1, -1, -2])
txt = open('/home/hatch/workspace/bsd-consolidation/clones/143a1/Towers/BSD/HassePrimeSet.lean').read()
tab = {int(p): int(v) for p, v in re.findall(r'\((\d+),\s*(-?\d+)\)', txt)}
print(f"PIN table entries: {len(tab)}")

nprimes = int(pari.primepi(8563))
allprimes = [int(x) for x in pari.primes(nprimes)]
good = [p for p in allprimes if p not in (11, 13)]
print(f"primes <= 8563: {len(allprimes)}; good (excl 11,13): {len(good)}")
missing = [p for p in good if p not in tab]
extra = [p for p in tab if p not in set(good)]
print(f"missing from table: {missing[:5]}  extra in table: {extra[:5]}")

bad = []
for p in good:
    ap = int(pari.ellap(E, p))
    if tab.get(p) != ap:
        bad.append((p, tab.get(p), ap))
print(f"mismatches: {len(bad)}  {bad[:5]}")
print("G0:", "PASS" if (not bad and not missing and not extra and len(tab) == len(good)) else "FAIL")
