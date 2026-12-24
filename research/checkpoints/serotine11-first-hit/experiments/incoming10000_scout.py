"""Unverified candidate discovery, requiring later original-definition Lean checks."""
import json
import time
from pathlib import Path

def candidate(n):
    values = [n]
    widths = [len(str(n))]
    if str(n) == str(n)[::-1]:
        return None
    for j in range(5):
        nxt = values[-1] + int(str(values[-1])[::-1])
        width = len(str(nxt))
        if width - widths[-1] != int(j == 0):
            return None
        if (str(nxt) == str(nxt)[::-1]) != (j == 4):
            return None
        values.append(nxt)
        widths.append(width)
    return {"seed": n, "values": values, "widths": widths,
            "source_terminal_carries": [1, 0, 0, 0, 0]}

started = time.monotonic()
found = []
checked_end = 100
for n in range(100, 2_000_000):
    hit = candidate(n)
    checked_end = n + 1
    if hit is not None:
        found.append(hit)
        if len(found) == 3:
            break
result = {
    "status": "UNVERIFIED_INTEGER_SCOUT_ONLY",
    "range_start_inclusive": 100,
    "range_end_exclusive_reached": checked_end,
    "planned_range_end_exclusive": 2_000_000,
    "candidates": found,
    "elapsed_seconds": time.monotonic() - started,
    "claim": "No Lean acceptance or universal nonexistence is asserted."
}
Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n")
print(json.dumps(result, indent=2))
