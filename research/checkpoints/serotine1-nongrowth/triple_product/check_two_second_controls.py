#!/usr/bin/env python3
"""Two fixed analytic controls; no seed enumeration or orbit search."""
import hashlib
import json
from pathlib import Path

BASE = Path(__file__).resolve().parent
K = 5
W = 16
CORE = 100529

def reverse(n):
    return int(str(n)[::-1])

def digits(n):
    return [int(c) for c in str(n)[::-1]]

def profile(n):
    d = digits(n)
    return [d[i] + d[-1-i] for i in range(len(d))]

def carry_trace(q):
    c = [0]
    for a in q:
        c.append((a + c[-1]) // 10)
    return c

def control(label, envelope, expected_second):
    seed = envelope + CORE * 10 ** K
    xs = [seed]
    for _ in range(5):
        xs.append(xs[-1] + reverse(xs[-1]))
    widths = [len(str(x)) for x in xs]
    pal = [x == reverse(x) for x in xs]
    rows = [profile(x) for x in xs]
    carries = [carry_trace(q) for q in rows[:-1]]
    clock = [c[-1] for c in carries]
    assert widths == [16, 17, 17, 17, 17, 17], widths
    assert pal == [False, False, False, False, False, True], pal
    assert clock == [1, 0, 0, 0, 0], clock
    assert rows[1][0] == 1 and rows[1][1] == expected_second
    return dict(label=label, seed=seed, orbit=xs, reversed=[reverse(x) for x in xs],
                widths=widths, palindrome=pal, full_column_sums=rows,
                complete_carry_traces=carries, terminal_carry_clock=clock,
                post_growth_outer=rows[1][0], post_growth_second=rows[1][1])

result = dict(status="computational-only; Lean verification pending",
              scope="Exactly two predeclared analytic controls. No orbit196 occurrence or earlier seed ancestry is asserted.",
              constants=dict(k=K, width=W, core=CORE),
              source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              controls=[control("second-zero", 9*10**15 + 9*10**14 + 1, 0),
                        control("second-one", 9*10**15 + 1, 1)])
dest = BASE / "two_second_controls.json"
dest.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(dict(output=str(dest), sha256=hashlib.sha256(dest.read_bytes()).hexdigest(),
                     controls=[{k: r[k] for k in ("label", "seed", "orbit", "widths", "terminal_carry_clock", "post_growth_second")} for r in result["controls"]]), indent=2))
