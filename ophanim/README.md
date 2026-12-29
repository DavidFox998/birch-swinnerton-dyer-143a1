# Ophanim BSD Comptometer — the BSD calculator, served

The Ophanim BSD Comptometer is a thin wrapper around `bsd_calculator.py` (the BSD
calculator, builds D1–D4). It adds no mathematics of its own: a
referee types a curve's a-invariants, the wrapper runs the calculator
itself on that curve, and returns the calculator's own record — Q,
κ, rank/descent with its saturation verdict, Ω, L*, and the
balance-sheet closer's verdict — each value typed as it was computed.

**Live:** https://ophanim.zerobeacon.ai — the Comptometer as served (JSP-000003; build record DOI `10.5281/zenodo.24708601`, version `bsd-d5-final-2026-11-30`).

The name is Ezekiel's: the wheels within wheels, covered with eyes —
layers turning inside layers, and nothing computed goes unwatched.

## Files

| File | What it is |
|---|---|
| `ophanim_api.py` | The wrapper (Python standard library only). |
| `Q-CURVESET.json` | The banked Q curveset: the seven demo curves with a-invariants, bad primes, Q, and the semistable/additive case for each, plus the conductor-147 measurement. Served at `/api/curveset`. |
| `bsd_calculator.py` | **Required alongside the wrapper** (not duplicated in this folder): the calculator itself. Its canonical home is the pistus-theoria methodology folder (`nundin/methodology/bsd_calculator.py`); the submission packet carries it. Copy it next to `ophanim_api.py` before running. |

## Setup

```sh
python3 -m venv venv && . venv/bin/activate   # Python 3.11+
pip install cypari2                            # the calculator's only dependency
cp /path/to/bsd_calculator.py .                # alongside ophanim_api.py
python3 ophanim_api.py                         # listens on port 8901
```

Environment knobs: `OPHANIM_PORT` (default 8901), `OPHANIM_TIMEOUT`
(seconds per curve, default 240).

## Use

- **Browser:** open `/` — a plain input page: five a-invariant
  fields, the demo set as buttons, values back as a table.
- **One curve, JSON:**
  `GET /api/curve?ainvs=0,-1,1,-1,-2`
  returns `{"service": "ophanim", "typing_note": ..., "pass": ...,
  "curve": {layer1, rank, omega, lstar, balance}}` — the calculator's
  single-curve record, verbatim.
- **The banked Q set:** `GET /api/curveset`.
- **Health:** `GET /health`.

The calculator also runs standalone, with no wrapper at all:

```sh
python3 bsd_calculator.py 0,-1,1,-1,-2          # any curve, human-readable
python3 bsd_calculator.py --json 0,-1,1,-1,-2   # any curve, one JSON document
python3 bsd_calculator.py                       # the seven-curve demo set
```

## Typing — read this before quoting a value

Values from the live endpoint are **computed on the spot** and typed
as the run types them. The banked certificates — the Ω interval
traps, the descent certificates, the Π closures — exist only for the
curves they were built on (143a1, 11a1, 37a1, and 389a1's descent);
for those curves the calculator's tables carry the PROVED rows. For
any other curve, a live rank or Ω is a computation, not a
certificate, and Ophanim never upgrades one into the other.

## Limits

- One calculator run at a time (the runs are CPU-bound); requests
  queue. Q and Layer 1 return in seconds on ordinary conductors; the
  full stack on a large conductor can take minutes — past
  `OPHANIM_TIMEOUT` the endpoint answers 504 and says so.
- Live-endpoint inputs are capped at |aᵢ| ≤ 10⁹. The standalone
  calculator has no such cap.

## Live instance

A public instance runs for the Justin Sun Awards × MathDB filing
(JSP-000003) so referees and judges can use it without installing
anything. Its address is recorded in the submission packet and in
the repo's main README at filing time.
