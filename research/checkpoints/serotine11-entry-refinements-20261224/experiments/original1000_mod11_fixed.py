"""Reproduce one fixed constructed control, not a seed or graph census.

This archives preparatory arithmetic already inspected in this session.
Original1000Mod11Control.lean is the pending Lean version; Python success
is not Lean compilation, official replay, or a P196 verdict.
"""
from pathlib import Path
import hashlib
import json

def step(n):
    return n + int(str(n)[::-1])

def columns(n):
    ds = [int(x) for x in str(n)[::-1]]
    return [a + b for a, b in zip(ds, ds[::-1])]

def terminal_carry(n):
    c = 0
    for q in columns(n):
        c = (q + c) // 10
    return c

def main():
    a = 8
    pairs, half = [], []
    for i in range(2 * a):
        q = 10 if i % 2 == 0 else 17
        delta = 0 if i % 2 == 0 else (1 if i // 2 < a // 2 else -1)
        pairs.append(q)
        half.append((q + delta) // 2)
    pairs.append(16)
    half.append(8)
    ds = half + list(reversed([q - d for q, d in zip(pairs, half)]))
    seed = sum(d * 10 ** i for i, d in enumerate(ds))
    expected = [
        5858585859595959888585858595959595,
        11818181818181818778181818181818180,
        20000000000000006559999999999999991,
        40000000000000002119999999999999993,
        79999999999999993239999999999999997,
    ]
    trace = [seed]
    for _ in range(4):
        trace.append(step(trace[-1]))
    assert trace == expected
    assert all(0 <= d <= 9 for d in ds) and ds[-1] != 0
    assert columns(seed) == [10, 17] * 8 + [16, 16] + [17, 10] * 8
    full_frame = [1] + [9] * 15 + [15, 14, 15] + [9] * 15 + [1]
    assert columns(trace[1]) == full_frame
    assert [terminal_carry(n) for n in trace[:-1]] == [1, 0, 0, 0]
    assert [str(n) == str(n)[::-1] for n in trace] == [False] * 4 + [True]
    actual = 196
    for _ in range(120):
        actual = step(actual)
    rows = []
    for j, n in enumerate(trace):
        w = len(str(n))
        assert n % 99 == actual % 99
        assert n % 11 == actual % 11 == 0
        assert n % 9 == actual % 9
        assert 120 + j + 11 <= 4 * w
        assert 2 * w <= 120 + j + 7
        rows.append({
            "addition": j, "number": str(n), "width": w,
            "palindrome": str(n) == str(n)[::-1],
            "terminal_carry": terminal_carry(n) if j < 4 else None,
            "mod99": n % 99, "mod11": n % 11, "mod9": n % 9,
            "comparison_actual196_clock": 120 + j,
            "actual196_mod99": actual % 99,
            "lower_width_bound": [120 + j + 11, 4 * w],
            "upper_width_bound": [2 * w, 120 + j + 7],
        })
        actual = step(actual)
    source = Path(__file__).resolve().parents[1] / "P196/Direct196Nongrowth/Original1000Mod11Control.lean"
    result = {
        "status": "FIXED_ARITHMETIC_REPRODUCED_LEAN_PENDING",
        "scope": "one fixed constructed seed; no census or orbit196 membership assertion",
        "lean_source": str(source),
        "lean_source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "native_commands_run": [],
        "source_pair_word": columns(seed),
        "postgrowth_full_frame": full_frame,
        "clock": [1, 0, 0, 0], "first_palindrome_addition": 4,
        "rows": rows,
    }
    out = Path(__file__).with_suffix(".json")
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "output": str(out),
                      "sha256": hashlib.sha256(out.read_bytes()).hexdigest(),
                      "lean_source_sha256": result["lean_source_sha256"],
                      "fixed_seed_count": 1, "rows": len(rows)}))

if __name__ == "__main__":
    main()
