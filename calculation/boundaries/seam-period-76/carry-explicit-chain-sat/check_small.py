#!/usr/bin/env python3
"""Exhaustive cross-check at small widths: literal Lean-port survival histogram from phase 0
versus the cell-level C++ model (lapcount).  Usage: python3 check_small.py W"""
import sys, itertools, subprocess
from n76_spec import seamGuards, nextSeam
W = int(sys.argv[1])
cnt = [0] * 78
for Q in itertools.product(range(19), repeat=W):
    Q = list(Q); t = 0
    while t < 76 and seamGuards(t, Q):
        Q = nextSeam(t, Q); t += 1
    cnt[t] += 1
ge = [0] * 78; s = 0
for k in range(76, -1, -1):
    s += cnt[k]; ge[k] = s
lit = " ".join(f"{k}:{ge[k]}" for k in range(77) if ge[k] > 0)
cpp = subprocess.run(["./lapcount", str(W)], capture_output=True, text=True).stdout.strip().splitlines()[-1].strip()
print(f"W={W} literal : {lit}")
print(f"W={W} cell-lvl: {cpp}")
print("MATCH" if lit == cpp else "MISMATCH")
