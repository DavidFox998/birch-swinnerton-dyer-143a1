#!/usr/bin/env python3
"""
Ophanim BSD Comptometer — the BSD calculator, served.

A thin wrapper around bsd_calculator.py (builds D1-D4). It adds no
mathematics of its own: every value it returns is produced by running
the calculator itself on the requested curve and relaying the
calculator's own JSON record.

Endpoints
  GET /                     a plain input page (a-invariants in, values out)
  GET /api/curve?ainvs=a1,a2,a3,a4,a6
                            run the calculator on one curve; returns its
                            JSON record (layers 1-6 as computed live)
  GET /api/curveset         the banked Q curveset (Q-CURVESET.json)
  GET /health               {"status": "ok", ...}

Typing note (the honesty rule of the house): values returned here are
computed live on this machine. Where the calculator's banked tables
cover a curve (the demo set), its rows carry their banked typings
(PROVED / COMPUTED / ...). For any other curve the live run computes
what it can and types it as the run types it — a live value is not a
banked certificate, and this wrapper never upgrades one into the other.

Setup: see README.md in this folder. In brief: Python 3.11+, 
pip install cypari2, bsd_calculator.py and Q-CURVESET.json alongside
this file, then:  python3 ophanim_api.py   (port: $OPHANIM_PORT, 8901)
"""

import json
import os
import re
import subprocess
import sys
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs

HERE = os.path.dirname(os.path.abspath(__file__))
CALCULATOR = os.path.join(HERE, "bsd_calculator.py")
CURVESET = os.path.join(HERE, "Q-CURVESET.json")
PORT = int(os.environ.get("OPHANIM_PORT", "8901"))
TIMEOUT_S = int(os.environ.get("OPHANIM_TIMEOUT", "240"))
MAX_ABS = 10**9

AINVS_RE = re.compile(r"^-?\d+(,-?\d+){4}$")
_run_lock = threading.Lock()  # one calculator run at a time (CPU-bound)

PAGE = """<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Ophanim BSD Comptometer</title>
<style>
 body{font-family:Georgia,serif;background:#100d08;color:#f4edda;margin:0;padding:24px 16px 48px}
 .wrap{max-width:860px;margin:0 auto}
 h1{font-size:26px;margin:0 0 4px}
 .sub{color:#bcb198;font-style:italic;margin-bottom:18px}
 label{font-family:ui-monospace,Menlo,monospace;font-size:12px;letter-spacing:.08em;color:#bcb198}
 input{font-family:ui-monospace,Menlo,monospace;font-size:16px;background:#1a1611;color:#f4edda;
   border:1px solid #38301f;padding:9px 10px;width:64px;text-align:center}
 button{font-family:ui-monospace,Menlo,monospace;font-size:14px;background:#211b13;color:#e8c84a;
   border:1px solid #c9a227;padding:10px 18px;cursor:pointer}
 .demo button{color:#f4edda;border-color:#38301f;padding:6px 11px;font-size:13px}
 table{border-collapse:collapse;width:100%;margin-top:16px;font-size:14px}
 td{border-top:1px solid #38301f;padding:6px 8px;vertical-align:top}
 td.k{font-family:ui-monospace,Menlo,monospace;font-size:11px;color:#8d8268;white-space:nowrap;width:130px}
 td.v{font-family:ui-monospace,Menlo,monospace;font-size:12.5px;word-break:break-word}
 .note{color:#8d8268;font-size:13px;font-style:italic;margin-top:14px}
 .err{color:#e07a5f;font-family:ui-monospace,Menlo,monospace;font-size:13px;margin-top:12px}
</style></head><body><div class="wrap">
<h1>Ophanim BSD Comptometer</h1>
<div class="sub">The BSD calculator. Enter a curve&rsquo;s a-invariants; the calculator runs and returns its values, typed as computed.</div>
<div>
 <label>a1</label> <input id="a1" value="0"> <label>a2</label> <input id="a2" value="-1">
 <label>a3</label> <input id="a3" value="1"> <label>a4</label> <input id="a4" value="-1">
 <label>a6</label> <input id="a6" value="-2">
 <button onclick="run()">Compute</button>
</div>
<div class="demo" style="margin-top:12px">
 <span style="color:#8d8268;font-size:13px;font-style:italic">demo set:</span>
 <button onclick="setv([0,-1,1,-1,-2])">143a1</button>
 <button onclick="setv([0,-1,1,-10,-20])">11a1</button>
 <button onclick="setv([0,0,1,-1,0])">37a1</button>
 <button onclick="setv([0,1,1,-2,0])">389a1</button>
 <button onclick="setv([0,0,1,0,-7])">27a1</button>
 <button onclick="setv([0,0,0,4,0])">32a1</button>
 <button onclick="setv([0,0,0,0,1])">36a1</button>
</div>
<div id="out"></div>
<div class="note">Values are computed live by bsd_calculator.py on this machine. Banked certificates (Omega traps, descent certificates) exist only for the curves they were built on; a live value is typed as computed, never upgraded. Q-curveset: <a href="/api/curveset" style="color:#c9a227">/api/curveset</a></div>
<script>
function setv(v){['a1','a2','a3','a4','a6'].forEach((k,i)=>document.getElementById(k).value=v[i]); run();}
function row(k,v){return '<tr><td class="k">'+k+'</td><td class="v">'+v+'</td></tr>';}
async function run(){
  const out=document.getElementById('out');
  const a=['a1','a2','a3','a4','a6'].map(k=>document.getElementById(k).value.trim()).join(',');
  out.innerHTML='<p style="color:#bcb198;font-style:italic">computing&hellip; (large conductors can take a minute)</p>';
  try{
    const r=await fetch('/api/curve?ainvs='+encodeURIComponent(a));
    const d=await r.json();
    if(!r.ok){ out.innerHTML='<div class="err">'+(d.error||'error')+'</div>'; return; }
    const c=d.curve, l1=c.layer1;
    let h='<table>';
    h+=row('N', l1.N+'  (root number '+(l1.w>0?'+':'')+l1.w+')');
    h+=row('BAD PRIMES', l1.primes.map(p=>'p='+p.p+' f='+p.f+' ('+(p.f==1?'multiplicative':'additive')+') c='+p.c).join(' &middot; '));
    h+=row('Q', '<b style="color:#e8c84a;font-size:16px">'+l1.Q+'</b> &nbsp;'+l1.case+(l1.Q===l1.N*l1.N?' &mdash; Q = N&sup2;':' &mdash; Q &lt; N&sup2; = '+(l1.N*l1.N)));
    h+=row('KAPPA', l1.kappa.mid);
    if(c.rank) h+=row('RANK', 'rank '+c.rank.r1+' &middot; saturation '+c.rank.sat_verdict+' &middot; typed '+c.rank.typing);
    if(c.omega) h+=row('OMEGA', JSON.stringify(c.omega).slice(0,300));
    if(c.lstar) h+=row('L*', JSON.stringify(c.lstar).slice(0,300));
    if(c.balance) h+=row('CLOSER', JSON.stringify(c.balance).slice(0,300));
    h+='</table>';
    out.innerHTML=h;
  }catch(e){ out.innerHTML='<div class="err">'+e+'</div>'; }
}
</script></div></body></html>
"""


def run_calculator(ainvs_str):
    """Run the calculator's own single-curve --json mode; return its doc."""
    with _run_lock:
        proc = subprocess.run(
            [sys.executable, CALCULATOR, "--json", ainvs_str],
            capture_output=True, text=True, timeout=TIMEOUT_S, cwd=HERE,
        )
    raw = proc.stdout
    start = raw.find("{")
    if start < 0:
        raise RuntimeError("calculator produced no JSON document")
    return json.loads(raw[start:])


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt, *args):
        sys.stderr.write("%s - %s\n" % (self.address_string(), fmt % args))

    def _send(self, code, body, ctype="application/json"):
        data = body.encode() if isinstance(body, str) else body
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        # The calculator is meant to be called from other pages (the
        # D5 app, a referee's own page) — allow cross-origin reads.
        self.send_header("Access-Control-Allow-Origin", "*")
        self.end_headers()
        self.wfile.write(data)

    def do_OPTIONS(self):
        self.send_response(204)
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Methods", "GET, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "*")
        self.send_header("Content-Length", "0")
        self.end_headers()

    def _json(self, code, obj):
        self._send(code, json.dumps(obj))

    def do_GET(self):
        u = urlparse(self.path)
        try:
            if u.path == "/":
                self._send(200, PAGE, "text/html; charset=utf-8")
            elif u.path == "/health":
                self._json(200, {"status": "ok", "service": "ophanim",
                                 "calculator": os.path.basename(CALCULATOR)})
            elif u.path == "/api/curveset":
                with open(CURVESET, "rb") as f:
                    self._send(200, f.read())
            elif u.path == "/api/curve":
                qs = parse_qs(u.query)
                ainvs = (qs.get("ainvs") or [""])[0].strip()
                if not AINVS_RE.match(ainvs):
                    return self._json(400, {"error": "ainvs must be five comma-separated integers: a1,a2,a3,a4,a6"})
                vals = [int(x) for x in ainvs.split(",")]
                if any(abs(v) > MAX_ABS for v in vals):
                    return self._json(400, {"error": "a-invariants too large for the live endpoint (|a_i| <= 10^9)"})
                try:
                    doc = run_calculator(ainvs)
                except subprocess.TimeoutExpired:
                    return self._json(504, {"error": f"calculator exceeded {TIMEOUT_S}s on this curve; Q and Layer 1 are fast, the full stack is per-curve work — try the curveset or run bsd_calculator.py locally"})
                except Exception as e:
                    return self._json(422, {"error": f"calculator could not run this curve: {e}"})
                curve = doc.get("curves", {}).get("input")
                if curve is None:
                    return self._json(422, {"error": "calculator returned no record for this curve (singular curve?)"})
                self._json(200, {
                    "service": "ophanim",
                    "typing_note": "computed live by bsd_calculator.py on this machine; banked PROVED rows exist only where the calculator's tables cover the curve",
                    "pass": doc.get("pass"),
                    "curve": curve,
                })
            else:
                self._json(404, {"error": "not found"})
        except BrokenPipeError:
            pass
        except Exception as e:
            try:
                self._json(500, {"error": str(e)})
            except Exception:
                pass


if __name__ == "__main__":
    if not os.path.exists(CALCULATOR):
        sys.exit(f"ophanim: {CALCULATOR} not found — place bsd_calculator.py alongside ophanim_api.py (see README.md)")
    srv = ThreadingHTTPServer(("0.0.0.0", PORT), Handler)
    print(f"ophanim listening on 0.0.0.0:{PORT}", flush=True)
    srv.serve_forever()
