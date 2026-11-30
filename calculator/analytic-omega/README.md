# Omega — Real Period for 143a1, Completing Layer 4
Goal: Omega from model's invariant differential, to same tolerance as L'(E,1) interval.
Method: period integral of dx/(2y + a1*x + a3) over real component(s), via AGM or certified quadrature.
Omega for 143a1 is certified in-Lean: 1.9699231645720704030216848380701058… inside [1.96992316457207040302168482, 1.96992316457207040302168486] (width 4e-26, OmegaCertE143.lean, trio-only; balance sheet row 10). Published values serve as checks, never inputs. An extended trap of width 1.0e-38 (same method, more steps) was compiled trio-only with no sorry in 2026-11 for the L12 closure; it is held in the consolidation workspace pending its own gated in-tree step and is NOT the certificate this directory holds — row 10 stands on the 4e-26 trap above. The 1.2583 carried by the older B01 definitional anchor lies outside the certified interval and is not Omega for this model. Validation data for all five test curves already banked.
Toolchain: Lean 4.12.0 declared. Tolerance never widened silently.
Sha stays UNMEASURED until Omega + R exist — Sha is residual, not a parameter.
