import StewardHasse143a1.Recount

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
/-- Recount of the single ledger entry at p = 9973: the independent
recount (powMod character sum) evaluated by the kernel. One prime per
module by measured necessity: a fresh process peaks at ~0.82 GB for
any single prime, while decides accumulated in one process retain
~0.28 GB each and OOM this VM from 16 primes up.
(Options precede the docstring: a docstring may not precede
`set_option ... in` — parse error, caught by the first box build.) -/
theorem prime9973_recount : decide (recount 9973 = 10021) = true := by
  decide +kernel
