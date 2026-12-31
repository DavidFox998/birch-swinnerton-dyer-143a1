#!/usr/bin/env python3
"""recount_token.py — the stranger recount of the Steward token map.

    python3 recount_token.py --map token-map.json --trees DIR
        [--all | --curve LABEL [--prime P ...] | --token CURVE:PRIME ...]

DIR holds one or more emitted curve trees, in any folders. A tree is found by
its EMISSION.txt, whose first line names the curve. No Lean, no network, and
no trust in the map: each claim a token makes is re-derived from the tree's
own bytes.

Completeness is gated separately, before any token is checked:
  0. keys:   the expected (curve, prime) keys are derived BEFORE the map is
             filtered — from the request itself (--token / --curve --prime)
             and from the trees' own Prime<p>.lean modules — never from the
             map — and each expected key must occur in the map exactly
             once. A duplicated key standing in for a missing one fails,
             however many tokens agree. (Hole found by Daniel Friedman,
             2026-12-31: the published map was complete, but this checker
             did not gate completeness — a doctored map with (36a1, 9973)
             replaced by a second (36a1, 9967) recounted 8,559/8,559.)

For each checked token:
  1. pin:    the curve's tree is found; its EMISSION.txt tree hash equals the
             token's tree_pin; and the tree hash recomputed from the tree's
             actual files (sha256 of the sorted "sha256  path" list,
             EMISSION.txt and .lake excluded, as emit_tree.py defines it)
             equals that recorded pin.
  2. module: StewardHasse<curve>/<module> exists, and its sha256 equals the
             token's module_sha256.
  3. value:  the module states exactly one theorem
             `prime<p>_recount : decide (recount <p> = <c>) = true`, with
             exactly one `decide +kernel`, whose p is the token's prime and
             whose c is the token's value.
The map's own hash is also recomputed and compared with its header.

It prints one verdict line per token and a summary, and exits 0 only if every
checked token agrees.
"""
import hashlib, json, os, re, sys

sys.dont_write_bytecode = True


def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()


def tree_hash(root):
    files = []
    for d, dirs, fs in os.walk(root):
        dirs[:] = sorted(x for x in dirs if not (d == root and x == ".lake"))
        for f in fs:
            rel = os.path.relpath(os.path.join(d, f), root).replace(os.sep, "/")
            if rel != "EMISSION.txt":
                files.append(rel)
    lines = [f"{sha_bytes(open(os.path.join(root, r), 'rb').read())}  {r}" for r in sorted(files)]
    return sha_bytes(("\n".join(lines) + "\n").encode("utf-8"))


def find_trees(top):
    trees = {}
    for d, dirs, fs in os.walk(top):
        dirs[:] = sorted(x for x in dirs if x != ".lake")
        if "EMISSION.txt" in fs:
            text = open(os.path.join(d, "EMISSION.txt"), encoding="utf-8").read()
            m = re.match(r"EMISSION — Steward Hasse (\S+)", text)
            pin = re.search(r"tree hash \(sha256 of the file list below\): ([0-9a-f]{64})", text)
            if m and pin:
                trees.setdefault(m.group(1), []).append((d, pin.group(1)))
            dirs[:] = []
    return trees


def main(argv):
    a = argv[1:]
    def take(name):
        if name in a:
            i = a.index(name)
            v = a[i + 1]
            del a[i:i + 2]
            return v
    mp, top = take("--map"), take("--trees")
    if not mp or not top:
        sys.stderr.write(__doc__)
        return 2
    doc = json.load(open(mp, encoding="utf-8"))
    toks = doc["tokens"]
    recomputed = sha_bytes(json.dumps(toks, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii"))
    map_ok = recomputed == doc.get("map_hash")
    print(f"map hash: header {doc.get('map_hash')} / recomputed {recomputed}: {'agrees' if map_ok else 'DISAGREES'}")
    all_flag = "--all" in a
    curve = take("--curve")
    named = set()
    while "--token" in a:
        c, p = take("--token").split(":")
        named.add((c, int(p)))
    primes = set()
    while "--prime" in a:
        primes.add(int(take("--prime")))
    if not (all_flag or named or curve):
        sys.stderr.write(__doc__)
        return 2
    trees = find_trees(top)
    tree_ok = {}
    for label, lst in trees.items():
        for root, pin in lst:
            tree_ok[(label, root)] = (pin, tree_hash(root) == pin)
    # --- completeness gate (Friedman fix, 2026-12-31): derive the expected
    # keys BEFORE filtering the map, and require each exactly once. The
    # derivation never reads the map's token list: keys come from the
    # request, or from the Prime<p>.lean modules of the curve's own tree.
    def chosen_root(label):
        cands = sorted(trees.get(label, []))
        if not cands:
            return None
        pins = {t["tree_pin"] for t in toks if t["curve"] == label}
        for root, pin in cands:
            if pin in pins:
                return root
        return cands[0][0]

    def tree_keys(label):
        root = chosen_root(label)
        if root is None:
            return None
        d = os.path.join(root, f"StewardHasse{label}")
        ks = set()
        if os.path.isdir(d):
            for f in os.listdir(d):
                m = re.fullmatch(r"Prime(\d+)\.lean", f)
                if m:
                    ks.add((label, int(m.group(1))))
        return ks

    key_fails = []
    if all_flag:
        expected = set()
        for label in sorted({t["curve"] for t in toks} | set(trees)):
            ks = tree_keys(label)
            if ks is None:
                key_fails.append(f"KEY FAIL {label}: tokens present but no tree under {top}; "
                                 f"the expected keys cannot be derived")
            else:
                expected |= ks
    elif named:
        expected = set(named)
    elif primes:
        expected = {(curve, p) for p in primes}
    else:
        ks = tree_keys(curve)
        if ks is None:
            key_fails.append(f"KEY FAIL {curve}: no tree under {top}; the expected keys cannot be derived")
            expected = set()
        else:
            expected = ks
    from collections import Counter
    counts = Counter((t["curve"], t["prime"]) for t in toks)
    for (c, p) in sorted(expected):
        n = counts.get((c, p), 0)
        if n == 0:
            key_fails.append(f"KEY FAIL missing {c} p={p}: expected exactly once in the map, found 0")
        elif n > 1:
            key_fails.append(f"KEY FAIL duplicate {c} p={p}: expected exactly once in the map, found {n}")
    if all_flag:
        for (c, p) in sorted(set(counts) - expected):
            key_fails.append(f"KEY FAIL unexpected {c} p={p}: in the map but in no tree's ledger modules")
    for kf in key_fails:
        print(kf)
    sel = toks if all_flag else [t for t in toks if (t["curve"], t["prime"]) in expected]
    if not sel and not key_fails:
        sys.stderr.write("no tokens selected\n")
        return 2
    for (label, root), (pin, ok) in sorted(tree_ok.items()):
        if not ok and any(t["curve"] == label for t in sel):
            print(f"TREE FAIL {label} at {root}: its files do not hash to its own EMISSION.txt pin {pin[:16]}…; "
                  f"every token checked against this tree fails its pin check")
    agree = pin_only = 0
    for t in sel:
        c, p = t["curve"], t["prime"]
        why = []
        cands = trees.get(c, [])
        if not cands:
            why.append(f"no tree for curve {c} under {top}")
            root = None
        else:
            match = [r for r, pin in cands if pin == t["tree_pin"]]
            root = match[0] if match else cands[0][0]
            pin = tree_ok[(c, root)][0]
            if pin != t["tree_pin"]:
                why.append(f"pin: tree EMISSION.txt {pin[:16]}… ≠ token {t['tree_pin'][:16]}…")
            elif not tree_ok[(c, root)][1]:
                why.append("TREE-PIN")
        if root:
            mpath = os.path.join(root, f"StewardHasse{c}", t["module"])
            if not os.path.isfile(mpath):
                why.append(f"module: {t['module']} missing")
            else:
                raw = open(mpath, "rb").read()
                h = sha_bytes(raw)
                if h != t["module_sha256"]:
                    why.append(f"module: sha256 {h[:16]}… ≠ token {t['module_sha256'][:16]}…")
                try:
                    src = raw.decode("utf-8")
                except UnicodeDecodeError:
                    src = raw.decode("utf-8", "replace")
                ms = re.findall(r"theorem prime(\d+)_recount : decide \(recount (\d+) = (\d+)\) = true", src)
                nd = len(re.findall(r"decide \+kernel", src))
                if len(ms) != 1 or nd != 1:
                    why.append(f"value: module states {len(ms)} prime theorem(s) and {nd} decide(s); expected 1 and 1")
                else:
                    pn, p2, cv = (int(x) for x in ms[0])
                    if not (pn == p2 == p):
                        why.append(f"value: theorem is for prime {p2} (named {pn}), token prime {p}")
                    if cv != t["value"]:
                        why.append(f"value: module states {cv}, token {t['value']}")
                if t["module"] != f"Prime{p}.lean":
                    why.append(f"module: name {t['module']} is not Prime{p}.lean")
        if why == ["TREE-PIN"]:
            pin_only += 1
        elif why:
            print(f"DISAGREE {c} p={p}: " + "; ".join(w if w != "TREE-PIN" else "pin: tree-level failure (above)" for w in why))
        else:
            agree += 1
            print(f"agree    {c} p={p} value={t['value']}")
    print(f"summary: {agree}/{len(sel)} tokens agree"
          + (f"; {pin_only} more fail only through the tree-level pin check" if pin_only else "")
          + f"; key integrity: {'PASS — every expected key exactly once' if not key_fails else f'FAIL ({len(key_fails)} key failure(s))'}"
          + f"; map hash {'agrees' if map_ok else 'DISAGREES'}")
    return 0 if agree == len(sel) and map_ok and not key_fails else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
