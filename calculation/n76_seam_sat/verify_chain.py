#!/usr/bin/env python3
"""Replay seam chains against (1) the literal port of the Lean seam checker and (2) exact big-integer
reverse-and-add.  Usage: python3 verify_chain.py witnesses.json   (every entry: width, t0, edges, Q0;
the orbit is regenerated with nextSeam and every edge must be accepted by seamGuards)."""
import json, sys
from n76_spec import seamGuards, nextSeam, integer_edge_holds, word, val, step, revnat, advance

W = json.load(open(sys.argv[1]))
allok = True
for name, w in W.items():
    if name == "note": continue
    t0, K, Q = w["t0"], w["edges"], w["Q0"]
    Qs = [Q]
    for i in range(K):
        Qs.append(nextSeam((t0 + i) % 76, Qs[-1]))
    ok = all(seamGuards((t0 + i) % 76, Qs[i]) for i in range(K))
    stop = seamGuards((t0 + K) % 76, Qs[K])      # the chain should end here (not required for validity)
    # integer-level replay; absolute phase t < 456 is used for the template data
    pairs = [(2, 2), (3, 5), (4, 2), (5, 7), (2, 9), (7, 3), (6, 6), (9, 4)]
    bad = sum(0 if integer_edge_holds(t0 + i, Qs[i], Qs[i + 1], a, k) else 1
              for i in range(K) for a, k in pairs)
    print(f"{name}: width {len(Q)}, {K} edges from phase {t0}: guards {'PASS' if ok else 'FAIL'}; "
          f"next guard {'passes' if stop else 'fails'}; integer reverse-and-add {K*len(pairs)} checks, {bad} failures")
    allok &= ok and bad == 0
sys.exit(0 if allok else 1)
