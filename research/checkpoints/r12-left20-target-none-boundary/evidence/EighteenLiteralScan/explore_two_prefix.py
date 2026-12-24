#!/usr/bin/env python3
"""Explore the exact two-coefficient/eighteen-nine domain once.

Uses the original previously reviewed exploratory transition unchanged.
The b=9 slice is reused verbatim from the existing nineteen-tail records.
The independent authoritative target is a proposed original-definition
Lean certificate. This script supplies no proof assumptions.
"""
import collections
import gzip
import hashlib
import importlib.util
import json
import time
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
ORIGINAL_SCRIPT = ROOT / "evidence/NineteenLiteralScan/explore.py"
ORIGINAL_RESULT = ROOT / "evidence/NineteenLiteralScan/exploratory_results.json"
ORIGINAL_SCRIPT_SHA = "ffa6e998afc4ffa49525e167ab36bf1c1e6413b1b285846bd2ac591ffcec8d98"
ORIGINAL_RESULT_SHA = "dc404d919e96d2dc9019e6d815699bec0ddecbb4342808af70b6facf865b1de5"
LEAN_SOURCES = [
    ROOT / "lean/P196/NeutralNineBoundaryClock/EighteenLiteral/Domain.lean",
    ROOT / "lean/P196/NeutralNineBoundaryClock/EighteenLiteral/Certificate.lean",
]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    started = time.monotonic()
    assert sha(ORIGINAL_SCRIPT) == ORIGINAL_SCRIPT_SHA
    assert sha(ORIGINAL_RESULT) == ORIGINAL_RESULT_SHA
    for p in LEAN_SOURCES:
        assert p.is_file(), f"Paired Lean source missing: {p}"
    prior = json.loads(ORIGINAL_RESULT.read_text())
    reused = {(q["x"], q["t"]): q for q in prior["scans"]}
    assert len(reused) == 1444
    spec = importlib.util.spec_from_file_location("reviewed_original_left20", ORIGINAL_SCRIPT)
    model = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(model)
    for item in prior["inputs"]:
        assert sha(model.ROOT / item["path"]) == item["sha256"]

    header = {
        "kind": "header", "status": "EXPLORATORY_PYTHON_ONLY_NOT_LEAN_ACCEPTANCE",
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "domain": "0<=a<19,0<=b<19,0<=t<76; [a,b]++9^18",
        "horizon": 228, "start_count": 27436,
        "reused_nineteen_tail_records": 1444, "new_trajectories": 25992,
        "original_script_sha256": ORIGINAL_SCRIPT_SHA,
        "original_result_sha256": ORIGINAL_RESULT_SHA,
        "original_inputs": prior["inputs"],
        "script_sha256": sha(Path(__file__)),
        "paired_lean_module": "P196.NeutralNineBoundaryClock.EighteenLiteral.Certificate",
        "paired_lean_declaration": "NeutralNineBoundaryClock.EighteenLiteral.survivors_eq_nil",
        "paired_lean_sources": [{"path": str(p.relative_to(ROOT)), "sha256": sha(p)} for p in LEAN_SOURCES],
    }
    raw_hash = hashlib.sha256()
    raw_bytes = 0
    histogram = collections.Counter()
    survivors = []
    longest = []
    maximum = -1
    reused_count = 0
    new_count = 0
    dest = OUT / "trajectories.jsonl.gz"
    with dest.open("wb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as archive:
        def emit(record):
            nonlocal raw_bytes
            line = (json.dumps(record, separators=(",", ":")) + "\n").encode()
            raw_hash.update(line)
            raw_bytes += len(line)
            archive.write(line)

        emit(header)
        for a in range(19):
            for b in range(19):
                for t in range(76):
                    if b == 9:
                        result = reused[a, t]
                        assert result["trace"][0]["row"] == [a, b] + [9] * 18
                        reused_count += 1
                        origin = "REUSED_EXISTING_NINETEEN_TAIL_RECORD"
                    else:
                        result = model.follow(t, [a, b] + [9] * 18, 228)
                        new_count += 1
                        origin = "NEW_ORIGINAL_TRANSITION_TRAJECTORY"
                    emit({"kind": "trajectory", "a": a, "b": b, "t": t,
                          "origin": origin, "result": result})
                    n = result["accepted_steps"]
                    histogram[n] += 1
                    if n > maximum:
                        maximum = n
                        longest = []
                    if n == maximum:
                        longest.append({"a": a, "b": b, "t": t})
                    if result["survives"]:
                        survivors.append({"a": a, "b": b, "t": t,
                                          "returns": result["returns"],
                                          "endpoint": result["endpoint"]})
    assert reused_count == 1444 and new_count == 25992
    summary = {**header, "kind": "summary", "reused_count": reused_count,
               "new_count": new_count, "survivors": survivors,
               "survivor_count": len(survivors),
               "returning_count": sum(q["returns"] for q in survivors),
               "maximum_accepted_steps": maximum, "longest_starts": longest,
               "accepted_step_histogram": dict(sorted(histogram.items())),
               "raw_sha256": raw_hash.hexdigest(), "raw_bytes": raw_bytes,
               "compressed_sha256": sha(dest), "compressed_bytes": dest.stat().st_size,
               "elapsed_seconds": time.monotonic() - started}
    (OUT / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps({k: summary[k] for k in ["status", "reused_count", "new_count",
                     "survivor_count", "returning_count", "maximum_accepted_steps",
                     "longest_starts", "compressed_sha256", "compressed_bytes", "elapsed_seconds"]}))


if __name__ == "__main__":
    main()
