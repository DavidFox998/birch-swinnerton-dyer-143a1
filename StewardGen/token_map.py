#!/usr/bin/env python3
"""token_map.py — Steward token map assembler (builder seat Claude, 2026-12-29).

Order: COMMAND-STEWARD-TOKENMAP-2026-12-29.md (sha256 a63a9aff...).

    python3 token_map.py [--out PATH]      (default: StewardGen/token-map.json)

It builds the token map from repo sources only:
  - StewardGen/ledgers/ledger-<curve>.json  (the values)
  - StewardGen/gate-reports/GATE-REPORT-<curve>.md  (the gated tree pin and the
    per-file SHA256SUMS)
It writes one token per gated entry:
    {curve, prime, value, type, tree_pin, module, module_sha256}
The output carries no clock, no absolute path and no network. Two builds from
the same repo state are byte-identical.

It HOLDs (exit 2, nothing written) when any of these fails:
  - a gate report is not SCOPE: FULL TREE, has a finding, does not record
    identity match, or does not record the ledger as equal on all four sides
    n/n;
  - the report's SHA256SUMS lacks a Prime<p>.lean line for a ledger prime, or
    lists a prime module the ledger lacks;
  - the per-curve or grand totals differ from the order's figures
    (1,223 x 5 + 1,222 x 2 = 8,559).
A mismatch is never fixed up.

Typing. `type` is PROVED. The verdict comes from Talitha's fleet gate,
recorded in the message of commit 36e8cc6f ("Brick A, gated PASS 2026-12-29")
and in the order. Each GATE-REPORT is the evidence pack, and by design it ends
"GATE: PENDING TALITHA". The map header records this source.
"""
import hashlib, json, os, re, sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
CURVES = ["143a1", "11a1", "37a1", "389a1", "27a1", "32a1", "36a1"]
EXPECT = {"143a1": 1223, "11a1": 1223, "27a1": 1223, "32a1": 1223, "36a1": 1223,
          "37a1": 1222, "389a1": 1222}
GRAND = 8559
VERDICT_SOURCE = ("Talitha's fleet gate, 2026-12-29: commit 36e8cc6f "
                  "('StewardGen: fleet GATE-REPORTs for all seven curves (Brick A, gated PASS 2026-12-29)') "
                  "and COMMAND-STEWARD-TOKENMAP-2026-12-29.md; each GATE-REPORT is the evidence pack and "
                  "ends 'GATE: PENDING TALITHA' by design")


def die(msg):
    sys.stderr.write("HOLD: " + msg + "\n")
    sys.exit(2)


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def read_report(label):
    path = os.path.join(HERE, "gate-reports", f"GATE-REPORT-{label}.md")
    if not os.path.isfile(path):
        die(f"{label}: gate report missing")
    text = open(path, encoding="utf-8").read()
    if not re.search(r"^SCOPE: FULL TREE$", text, re.M):
        die(f"{label}: gate report is not SCOPE: FULL TREE")
    m = re.search(r"^- findings: (\d+)$", text, re.M)
    if not m or m.group(1) != "0":
        die(f"{label}: gate report records findings")
    if not re.search(r"^- identity: match, \d+ files$", text, re.M):
        die(f"{label}: gate report does not record identity match")
    m = re.search(r"entries equal on all four sides \([^)]*\): (\d+)/(\d+)$", text, re.M)
    if not m or m.group(1) != m.group(2):
        die(f"{label}: gate report does not record the ledger equal on all four sides")
    pin = re.search(r"^- tree hash recomputed: ([0-9a-f]{64})$", text, re.M)
    pin2 = re.search(r"^- tree hash in EMISSION\.txt: ([0-9a-f]{64})$", text, re.M)
    if not pin or not pin2 or pin.group(1) != pin2.group(1):
        die(f"{label}: gate report tree pins missing or disagreeing")
    sums = {}
    block = text.split("```", 2)
    if len(block) < 3:
        die(f"{label}: gate report has no SHA256SUMS block")
    for line in block[1].splitlines():
        mm = re.match(r"^([0-9a-f]{64})  (\S.*)$", line)
        if mm:
            sums[mm.group(2)] = mm.group(1)
    return pin.group(1), sums, sha(path), int(m.group(1))


def main(argv):
    out = os.path.join(HERE, "token-map.json")
    if "--out" in argv:
        i = argv.index("--out")
        out = argv[i + 1]
    tokens, header_curves = [], []
    for label in CURVES:
        pin, sums, rsha, n_equal = read_report(label)
        led_path = os.path.join(HERE, "ledgers", f"ledger-{label}.json")
        d = json.load(open(led_path, encoding="utf-8"))
        entries = d["entries"] if isinstance(d, dict) else d
        prefix = f"StewardHasse{label}/Prime"
        listed = {}
        for rel, h in sums.items():
            mm = re.match(rf"^StewardHasse{label}/Prime(\d+)\.lean$", rel)
            if mm:
                listed[int(mm.group(1))] = h
        primes = [e["p"] for e in entries]
        if sorted(listed) != sorted(primes):
            extra = sorted(set(listed) - set(primes))[:5]
            missing = sorted(set(primes) - set(listed))[:5]
            die(f"{label}: SHA256SUMS prime modules differ from the ledger (extra {extra}, missing {missing})")
        if len(entries) != EXPECT[label] or n_equal != len(entries):
            die(f"{label}: {len(entries)} ledger entries, report equal-count {n_equal}, order expects {EXPECT[label]}")
        for e in entries:
            tokens.append({"curve": label, "prime": e["p"], "value": e["count"], "type": "PROVED",
                           "tree_pin": pin, "module": f"Prime{e['p']}.lean",
                           "module_sha256": listed[e["p"]]})
        header_curves.append({"curve": label, "entries": len(entries), "tree_pin": pin,
                              "gate_report": f"StewardGen/gate-reports/GATE-REPORT-{label}.md",
                              "gate_report_sha256": rsha,
                              "ledger": f"StewardGen/ledgers/ledger-{label}.json",
                              "ledger_sha256": sha(led_path),
                              "module_dir": f"StewardHasse{label}/"})
    if len(tokens) != GRAND:
        die(f"grand total {len(tokens)} != {GRAND}")
    map_hash = hashlib.sha256(canon(tokens).encode("ascii")).hexdigest()
    doc = {
        "title": "Steward token map — Brick A prime counts #E(F_p), one token per gated entry",
        "order": "COMMAND-STEWARD-TOKENMAP-2026-12-29.md (sha256 a63a9aff9a809808d5ed939a018bf512d0432575a90b4899fdcb210c7d985a05)",
        "repo": "DavidFox998/birch-swinnerton-dyer-143a1, branch steward-count-bsd, built at head 36e8cc6f35b45c4cd41c2828fe11e84ecb2fcb98",
        "value_meaning": "affine point count #E(F_p), as stated by theorem prime<p>_recount in the module",
        "type_meaning": "PROVED: the kernel decide in the module passed the fleet build and Talitha's gate",
        "type_source": VERDICT_SOURCE,
        "instruments": {
            "StewardGen/ledger_compute.py": sha(os.path.join(HERE, "ledger_compute.py")),
            "StewardGen/emit_tree.py": sha(os.path.join(HERE, "emit_tree.py")),
            "StewardGen/gate_runner.py": sha(os.path.join(HERE, "gate_runner.py")),
            "StewardGen/token_map.py": sha(os.path.abspath(__file__)),
        },
        "curves": header_curves,
        "grand_total": len(tokens),
        "map_hash_rule": "sha256 of json.dumps(tokens, sort_keys=True, separators=(',',':'), ensure_ascii=True), ASCII bytes",
        "map_hash": map_hash,
        "recount": "python3 StewardGen/recount_token.py --map token-map.json --trees <dir of emitted trees> --all",
        "no_finiteness_claim": "This map indexes point counts only. It makes no claim about BSD or the finiteness of Sha.",
        "tokens": tokens,
    }
    text = json.dumps(doc, indent=1, ensure_ascii=False) + "\n"
    with open(out, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    for c in header_curves:
        print(f"{c['curve']}: {c['entries']} tokens, tree pin {c['tree_pin']}")
    print(f"grand total {len(tokens)}; map hash {map_hash}; file sha256 {sha(out)}")


if __name__ == "__main__":
    main(sys.argv)
