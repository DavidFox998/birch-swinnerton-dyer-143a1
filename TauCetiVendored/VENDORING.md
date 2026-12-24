# Vendored TauCeti — route (b) port

This directory holds a vendored copy of part of the TauCeti project,
taken as our own sources (route (b) of the port priced by the TauCeti
pin probe, 2026-12-24).

- **Source repository:** https://github.com/TauCetiProject/TauCeti.git
- **Pinned revision:** `3bed7e37f3c504a99e8c07e9f309540812a7aa90`
  (the revision OpenAI's `openai/math` lake-manifest pins; TauCeti's
  own toolchain at that rev is `leanprover/lean4:v4.35.0-rc3`, its
  Mathlib pin `b63f6e8a68d220e3b3bc4f3792bb53650d375f24`, an ancestor
  of this tree's Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- **Contents:** the 358-file / 76,140-line union of the transitive
  import closures of three target modules —
  `TauCeti.NumberTheory.Chebotarev.Density.Chebotarev`,
  `TauCeti.NumberTheory.Chebotarev.AuxiliaryPrime`,
  `TauCeti.FieldTheory.GaloisCohomology.Kummer` —
  copied byte-identical from the pinned revision (sha256-verified
  file by file at vendoring time). No other TauCeti files are here.
- **License:** TauCeti is Apache-2.0; the upstream `LICENSE` text is
  copied verbatim beside this note (`LICENSE` in this directory).
  Upstream file headers are untouched.
- **Probe and port records:**
  `~/workspace/openai-bsd-audit-2026-12-23/probe-tauceti/PROBE-TAUCETI-RECORD.md`
  and `PORT-TAUCETI-RECORD.md` in the same bank.
- **Repair policy:** the vendored files build at this tree's pin
  (Lean/Mathlib v4.36.0) after a bounded set of drift repairs. Every
  repair is a separate commit on top of the byte-identical vendoring
  commit, so the diff against upstream stays auditable site by site.
  Upstream prose and theorem statements are never edited except at
  the named repair sites; no `sorry`, no added axioms, no statement
  weakening. The vendored library is wired in `lakefile.lean` as
  `lean_lib TauCeti` (srcDir here, the three targets as roots) and
  builds under TauCeti's own lib leanOptions (mathlibStandardSet
  linters, longFile 1500, `warningAsError = true`).
