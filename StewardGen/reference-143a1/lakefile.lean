import Lake
open Lake DSL

package steward_hasse_143a1 where
  -- The 143a1 Hasse primeset under steward custody: a standalone ledger
  -- and recount. Sole external dependency: Mathlib at the house pin.

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib StewardHasse143a1 where
  srcDir := "."
