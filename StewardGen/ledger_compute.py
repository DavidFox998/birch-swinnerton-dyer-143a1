#!/usr/bin/env python3
"""Steward ledger computation, parameterized by curve ainvs.
Replicates Recount.lean's character sum exactly:
  count(p) = sum over x in F_p of sqRoots_p( (a1*x + a3)^2 + 4*f(x) ),
  f(x) = x^3 + a2 x^2 + a4 x + a6  (mod p),
  sqRoots: 1 if d==0, 2 if d^((p-1)/2)==1 mod p, else 0.
The Lean kernel decide in each chunk is the verdict on every value this
script emits; a wrong value fails its chunk loudly, never silently.
"""
import json, sys

def sqroots(p, d):
    d %= p
    if d == 0: return 1
    return 2 if pow(d, (p - 1) // 2, p) == 1 else 0

def count_p(ainvs, p):
    a1, a2, a3, a4, a6 = ainvs
    tot = 0
    for x in range(p):
        f = (x*x*x + a2*x*x + a4*x + a6) % p
        d = ((a1*x + a3)*(a1*x + a3) + 4*f) % p
        tot += sqroots(p, d)
    return tot

def ledger(ainvs, primes):
    return [{"p": p, "count": count_p(ainvs, p)} for p in primes]

if __name__ == "__main__":
    primes = [e["p"] for e in json.load(open(sys.argv[1]))]  # prime list from 143a1 ledger
    ainvs = json.loads(sys.argv[2])
    out = ledger(ainvs, primes)
    json.dump(out, open(sys.argv[3], "w"), indent=1)
    print("entries:", len(out), "first:", out[0], "last:", out[-1])
