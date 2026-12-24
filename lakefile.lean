import Lake
open Lake DSL

package birch_swinnerton_dyer_143a1 where
  -- keep package name exactly as repo

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

-- Main 8 files in lean/ — honest path
-- 01_genus_X0_143, 02_hecke_operators, 03_qexpansion_closed_HONEST, BQF, S4, C5,C6,C7 + HasseWiles HONEST
@[default_target]
lean_lib lean where
  srcDir := "lean"

-- Bost bound S₄ = {2,3,19,191} C=11.422 >2√13
lean_lib BostBound143 where
  srcDir := "."

-- Tier C 127 files — hasseprimset/BSD_Genesis*.lean — 1061 primes 1009..9999
lean_lib hasseprimset where
  srcDir := "."

-- Towers/BSD/ — Genesis 762, 763 honest point counts via E143_Finset by decide
lean_lib Towers where
  srcDir := "."

-- Assessed batch 5: Frobenius quadratics at the listed primes
lean_lib BSD_Assessed_Batch5 where
  srcDir := "."

lean_lib BSD_Assessed_Batch6 where
  srcDir := "."

lean_lib BSD_Assessed_Batch7 where
  srcDir := "."

lean_lib BSD_Assessed_Batch8 where
  srcDir := "."

lean_lib BSD_Assessed_Batch9 where
  srcDir := "."

lean_lib BSD_Assessed_Batch4 where
  srcDir := "."

lean_lib BSD_Assessed_Batch10 where
  srcDir := "."

lean_lib BSD_Assessed_Batch1 where
  srcDir := "."

lean_lib BSD_Assessed_Batch2 where
  srcDir := "."

lean_lib BSD_Hasse_1061_Primes_Audit_143a1 where
  srcDir := "."

-- Track B wiring (Machine Order v2.1, Task B route (a), STAGED IN
-- SCRATCH ONLY): register the Track B files under their own bare
-- module names so their flat cross-imports resolve in-package.
lean_lib TrackB where
  srcDir := "Towers/BSD"
  roots := #[`TrackB_LocalTateDuality, `TrackB_LocalTateSublemmas,
    `TrackB_PoitouTate, `TrackB_PoitouTateSublemmas,
    `TrackB_SelmerBound, `TrackB_SelmerBoundSublemmas,
    `TrackB_LocalTateProofs, `TrackB_PoitouTateProofs,
    `TrackB_SelmerBoundProofs]

-- Vendored TauCeti (route (b) port, 2026-12-24): the 358-file union
-- closure of the Chebotarev / AuxiliaryPrime / Kummer targets, frozen
-- at TauCeti 3bed7e37f3c504a99e8c07e9f309540812a7aa90. See
-- TauCetiVendored/VENDORING.md. Builds under TauCeti's own lib
-- leanOptions (mathlibStandardSet, longFile 1500, warningAsError).
lean_lib TauCeti where
  srcDir := "TauCetiVendored"
  roots := #[`TauCeti.NumberTheory.Chebotarev.Density.Chebotarev,
    `TauCeti.NumberTheory.Chebotarev.AuxiliaryPrime,
    `TauCeti.FieldTheory.GaloisCohomology.Kummer]
  globs := #[.submodules `TauCeti]
  leanOptions := #[
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`weak.linter.style.longFile, 1500⟩,
    ⟨`weak.linter.style.longFileDefValue, 1500⟩,
    ⟨`weak.linter.style.header, true⟩,
    ⟨`warningAsError, true⟩]
