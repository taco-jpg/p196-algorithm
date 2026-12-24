"""Independent arithmetic receipt for the new different-seed Lean control.

This script checks ordinary reverse-and-add directly with decimal integers.
It queries the existing W3 tree without regenerating a graph or guard.
Its Lean counterpart is P196Research13.BNineClockControl; this receipt is
not Lean compilation or kernel verification, and asserts no196 membership.
"""
from pathlib import Path
import datetime
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SEED = 3391995599996000070007
ORIGINAL = 9391995599996000070001


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def reverse(n):
    return int(str(n)[::-1])


def orbit(n, count):
    values = [n]
    for _ in range(count):
        values.append(values[-1] + reverse(values[-1]))
    return values


def digits(n):
    return [int(x) for x in str(n)[::-1]]


def coefficients(n):
    ds = digits(n)
    return [a + b for a, b in zip(ds, reversed(ds))]


def carry_trace(word):
    cs = [0]
    for a in word:
        cs.append((a + cs[-1]) // 10)
    return cs


old = HERE / "BDeltaOneIncomingProfiles_static_check.py"
namespace = {"__file__": str(old), "__name__": "reused_original_W3_reader"}
exec(compile(old.read_text().split("\nfixed =", 1)[0], str(old), "exec"), namespace)

values = orbit(SEED, 10)
widths = [len(str(n)) for n in values]
rows = [coefficients(n) for n in values]
carry_rows = [carry_trace(q) for q in rows]
clock = [cs[-1] for cs in carry_rows[:10]]
guards = [namespace["old_guard"](q[:3]) for q in rows[:10]]
palindrome_times = [k for k, n in enumerate(values) if n == reverse(n)]
reference196 = orbit(196, 12)
expected_widths = [22,23,23,23,23,24,25,25,25,25,26]
expected_clock = [1,0,0,0,1,1,0,0,0,1]
target = [11,11] + [0] * 8 + [11,11]
old_control = json.loads((HERE / "delta_one_nine_control_recovery.json").read_text())["controls"][0]

assert SEED + 6 * (10**21 - 1) == ORIGINAL
assert coefficients(SEED) == coefficients(ORIGINAL)
assert values[1] == ORIGINAL + reverse(ORIGINAL)
assert list(map(str, values[1:])) == old_control["orbit"][1:]
assert widths == expected_widths
assert clock == expected_clock
assert all(widths[k + 1] == widths[k] + clock[k] for k in range(10))
assert palindrome_times == [10]
assert rows[9] == target + [0] + target
assert rows[0][:3] == [10,3,9]
assert all(g["lookup"] is not None for g in guards)
assert all(n % 11 == 0 for n in values)
assert all(n % 9 == reference196[k + 2] % 9 for k, n in enumerate(values))

source = ROOT / "lean/P196Research13/BNineClockControl.lean"
record = {
    "status": "ARITHMETIC_CHECK_ONLY_NOT_LEAN_VERIFICATION",
    "created_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "seed": str(SEED),
    "original_control_seed": str(ORIGINAL),
    "seed_adjustment": "new + 6*(10^21-1) = original",
    "same_original_coefficient_word": True,
    "same_original_successor": True,
    "values": list(map(str, values)),
    "widths": widths,
    "clock": clock,
    "coefficient_rows": rows,
    "carry_traces": carry_rows,
    "first_palindrome_index": 10,
    "palindrome_indices_through_10": palindrome_times,
    "all_original_W3_source_guards": guards,
    "mod11": [n % 11 for n in values],
    "mod9": [n % 9 for n in values],
    "shifted_orbit196_mod9": [reference196[k + 2] % 9 for k in range(11)],
    "lean_counterpart": str(source),
    "lean_source_sha256": sha(source) if source.exists() else None,
    "reused_W3_reader_sha256": sha(old),
    "original_tree_sources": [{"path": str(p), "sha256": sha(p)} for p in namespace["tree_files"]],
    "original_control_recovery_sha256": sha(HERE / "delta_one_nine_control_recovery.json"),
    "native_processes_started": 0,
    "graph_census_performed": False,
    "actual196_membership_claimed": False,
    "P196_resolution_claimed": False,
}
destination = HERE / "BNineClockControl_arithmetic.json"
destination.write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps({"receipt": str(destination), "receipt_sha256": sha(destination),
                  "values": record["values"], "source_prefixes": [q[:3] for q in rows[:10]],
                  "widths": widths, "clock": clock, "mod9": record["mod9"]}, indent=2))
