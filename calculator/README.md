# calculator/ — the analytic instruments

The two analytic workrooms of the 143a1 build: the E1 bounds that
certify L′(E,1), and the period work that certifies Ω. Each subfolder
carries its own README with its goal, method, and standing result.

| Folder | What it holds |
|---|---|
| `analytic-e1/` | The E1 kernel bounds and the Lean certificate for the L′(E,1) interval (Stage 2). |
| `analytic-omega/` | The real-period work: Ω for 143a1 certified in Lean (trap width 4e-26, OmegaCertE143.lean, trio-only). |

The seven-layer calculator itself — `bsd_calculator.py`, the
**Ophanim BSD Comptometer** (builds D1–D4) — is not duplicated here:
its canonical home is the pistus-theoria methodology folder, the
submission packet carries it, and its served form lives in this
repo's `ophanim/` folder. The instruments in this folder are two of
the layers that calculator stands on.
