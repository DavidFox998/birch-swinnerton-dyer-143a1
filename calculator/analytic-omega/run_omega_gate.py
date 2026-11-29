"""Omega gate: computed real periods vs published values (LMFDB,
fetched live 2026-11-27, banked at Stage 2) on the five declared
test curves. Published values are check targets only, widened by
their own rounding (half a unit of the last printed digit)."""
import sys
sys.path.insert(0, ".")
import mpmath as mp
from omega import real_period

mp.mp.dps = 80

CURVES = [
    ("11a1",  [0, -1, 1, -10, -20], "1.2692093042795534216887946168"),
    ("27a1",  [0, 0, 1, 0, -7],     "1.7666387502854499573136894996"),
    ("37a1",  [0, 0, 1, -1, 0],     "5.9869172924639192596640199589"),
    ("49a1",  [1, -1, 0, -2, -1],   "1.9333117056168115467330768390"),
    ("143a1", [0, -1, 1, -1, -2],   "1.9699231645720704030216848381"),
]

fails = []
for label, a, pub_s in CURVES:
    r = real_period(a)
    pub = mp.mpf(pub_s)
    decimals = len(pub_s.split(".")[1])
    half_ulp = mp.mpf(10) ** (-decimals) / 2
    gap = abs(r["omega"] - pub)
    # method agreement must sit far below the published check
    # resolution (half-ulp ~5e-29); observed spreads are ~1e-42
    methods_ok = r["spread"] < mp.mpf(10) ** (-35)
    pub_ok = gap <= half_ulp + mp.mpf(10) ** (-50)
    status = "PASS" if (methods_ok and pub_ok) else "FAIL"
    if status == "FAIL":
        fails.append(label)
    print(f"{label}: components={r['components']} disc={r['disc']}")
    print(f"  omega(quad)   = {mp.nstr(r['quad'], 35)}")
    print(f"  omega(formula)= {mp.nstr(r['formula'], 35)}")
    print(f"  omega(agm)    = {mp.nstr(r['agm'], 35)}")
    print(f"  method spread = {mp.nstr(r['spread'], 3)}  published gap = {mp.nstr(gap, 3)}"
          f"  (half-ulp {mp.nstr(half_ulp, 1)})  {status}")

print("OMEGA GATE PASS" if not fails else f"OMEGA GATE FAIL: {fails}")
