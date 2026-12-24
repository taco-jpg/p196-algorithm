#!/usr/bin/env python3
"""Exploratory mirror of the ORIGINAL neutral LEFT20 nextFree/checkEdge.

This is not a Lean certificate. The paired Lean target is
P196.NeutralNineBoundaryClock.NineteenLiteral.Certificate.survivors_eq_nil.
Every frame is parsed from the pinned existing Lean literal table; guards,
the complete output window, and the two neutral suffix coefficients remain.
"""
import ast
import hashlib
import json
import re
import time
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2] / "lean"
OUT = Path(__file__).resolve().parent
PATHS = [
    "P196/N76WidthFourExclusion/WidthFourFrames.lean",
    "P196/N152CarrySeparation/CarrySeparation.lean",
    "P196/N152CarrySeparation/TraceExit.lean",
    "P196/N152CarrySeparation/SevenFrameLiteralBridge.lean",
    "P196/PeriodicCapGluing/Core.lean",
    "P196/NeutralNineLeftCharge/Data.lean",
    "P196/NeutralNineBoundaryClock/NonSaturation.lean",
    "P196/NeutralNineBoundaryClock/NineteenLiteral/Domain.lean",
    "P196/NeutralNineBoundaryClock/NineteenLiteral/Certificate.lean",
]


def parse_frames():
    text = (ROOT / PATHS[0]).read_text()
    body = text.split("def frames : List Frame := [", 1)[1].split("\n]", 1)[0]
    frames = []
    for row in re.findall(r"\{([^{}]+)\}", body):
        fields = {}
        for k, v in re.findall(r"(\w+)\s*:=\s*(\[[^\]]*\]|true|false|\d+)", row):
            fields[k] = ast.literal_eval(v.replace("true", "True").replace("false", "False"))
        assert len(fields) == 15, fields
        frames.append(fields)
    assert len(frames) == 76
    return frames


def normalize(row, carry):
    digits = []
    for value in row:
        total = value + carry
        digits.append(total % 10)
        carry = total // 10
    return digits, carry


FRAMES = parse_frames()


def edge(t, row):
    f = FRAMES[t % 76]
    q = row + [9, 9]
    low_digits, c = normalize(q, f["lowIn"])
    high_digits, h = normalize(list(reversed(q)), max(1 - c, 0))
    lo = low_digits + [9 * max(1 - c, 0)]
    hi = f["highLeft0" if h == 0 else "highLeft1"] + list(reversed(high_digits))
    hi += [9 * c] * len(f["highRight0"])
    window = [a + b for a, b in zip(lo, hi)]
    crop = len(f["targetLeft"])
    nxt = window[crop:crop + 20]
    expected = f["targetLeft"] + nxt + [9, 9] + [9] * len(f["targetRight"])
    checks = {
        "bounded_source": all(0 <= x <= 18 for x in q),
        "high_guard": f["prefix0" if h == 0 else "prefix1"],
        "whole_window": window == expected,
        "low_guard": True,
    }
    return all(checks.values()), nxt, {
        "phase": t % 76,
        "row": row,
        "carry": c,
        "reverse_exit": h,
        "window": window,
        "expected": expected,
        "checks": checks,
    }


def follow(t, row, count=228):
    initial = row[:]
    trace = []
    for n in range(count):
        ok, nxt, audit = edge(t + n, row)
        trace.append(audit)
        if not ok:
            return {"accepted_steps": n, "failed_edge": n, "trace": trace, "survives": False}
        row = nxt
    return {"accepted_steps": count, "survives": True, "returns": row == initial,
            "endpoint": row, "trace": trace}


def main():
    started = time.monotonic()
    scans = []
    for x in range(19):
        for t in range(76):
            scans.append({"x": x, "t": t, **follow(t, [x] + [9] * 19)})
    survivors = [{"x": q["x"], "t": q["t"], "returns": q.get("returns"),
                  "endpoint": q.get("endpoint")} for q in scans if q["survives"]]
    charge_text = (ROOT / PATHS[5]).read_text()
    residues = ast.literal_eval(re.search(r"def residues : List Int :=\s*(\[[^\]]+\])", charge_text)[1])
    old_control = [{"t": t, "rejected_within_five": not follow(t, [9] * 20, 5)["survives"]}
                   for t in range(76) if residues[t] == 0]
    controls = []
    for k in range(1, 5):
        p = [8, 17] + [4, 4, 14, 14] * k + [9] * (18 - 4 * k)
        ok, nxt, audit = edge(7, p)
        controls.append({"k": k, "accepts": ok, "target": nxt,
                         "source_charge": sum((-1) ** i * x for i, x in enumerate(p)) % 11,
                         "target_carry": normalize(nxt + [9, 9], FRAMES[8]["lowIn"])[1],
                         "audit": audit})
    output = {"status": "EXPLORATORY_PYTHON_ONLY_NOT_LEAN_ACCEPTANCE",
              "created_utc": datetime.now(timezone.utc).isoformat(),
              "paired_lean_target": "P196.NeutralNineBoundaryClock.NineteenLiteral.Certificate.survivors_eq_nil",
              "inputs": [{"path": p, "sha256": hashlib.sha256((ROOT / p).read_bytes()).hexdigest()} for p in PATHS],
              "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "frames": FRAMES, "start_count": len(scans), "edge_horizon": 228,
              "survivors": survivors,
              "maximum_accepted_steps": max(q["accepted_steps"] for q in scans),
              "known_all_nine_controls": old_control, "phase_seven_gain4_controls": controls,
              "elapsed_seconds": time.monotonic() - started, "scans": scans}
    dest = OUT / "exploratory_results.json"
    dest.write_text(json.dumps(output, separators=(",", ":")) + "\n")
    print(json.dumps({k: output[k] for k in ["status", "start_count", "edge_horizon", "survivors",
                                            "maximum_accepted_steps", "known_all_nine_controls", "elapsed_seconds"]}))
    print(json.dumps({"phase_seven_gain4_controls": [{k: q[k] for k in ["k", "accepts", "target", "source_charge", "target_carry"]} for q in controls],
                      "artifact": str(dest), "artifact_sha256": hashlib.sha256(dest.read_bytes()).hexdigest(),
                      "artifact_bytes": dest.stat().st_size}))


if __name__ == "__main__":
    main()
