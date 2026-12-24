#!/usr/bin/env python3
"""Bounded exact relaxation and independent checks for three front cells.

Every reported certificate is computational until its separate Lean proof.
The verifier imports the previously pinned physical-model formula directly.
Each completed probe preserves its full table, even when infeasible or timed out.
"""
from pathlib import Path
import argparse
import array
import base64
import hashlib
import json
import math
import os
import resource
import struct
import subprocess
import sys
import time
import zlib

from front_three_cycle_lift import third_step

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "front_three_exact_potential"
CPP = ROOT / "front_three_exact_potential_search.cpp"
EXE = OUT / "relax"
N = 18 * 19**3


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (512*1024**2, 512*1024**2))
    resource.setrlimit(resource.RLIMIT_CPU, (90, 95))
    if hasattr(os, "sched_getaffinity"):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})


def enc(a, p, f, t):
    return (((a-1)*19+p)*19+f)*19+t


def edges():
    for a in range(1, 19):
      for p in range(19):
       for f in range(19):
        for t in range(19):
         old = enc(a, p, f, t)
         for d in (0, 1):
          g = (a+d)//10
          aa = 2*a+d if g == 0 else a%10+1
          for u in (0, 1):
           b = (p+(f+(t+u)//10)//10)//10
           er = 2*(1-g)*b+g
           pp, ff, tt = third_step(g, p, f, t, u)
           yield old, enc(aa, pp, ff, tt), g, er, d, u


def verify_cycle(report):
    cycle = report["cycle"]
    if not cycle:
        assert report["status"] != "POSITIVE_CYCLE"
        return None
    for k, edge in enumerate(cycle):
        a, p, f, t = edge["source"]
        d, u = edge["outer_input"], edge["deep_input"]
        assert 1 <= a <= 18 and all(0 <= x <= 18 for x in [p, f, t])
        assert d in (0, 1) and u in (0, 1)
        g = (a+d)//10
        aa = 2*a+d if g == 0 else a%10+1
        b = (p+(f+(t+u)//10)//10)//10
        assert edge["growth"] == g
        assert edge["erosion"] == 2*(1-g)*b+g
        assert edge["target"] == [aa, *third_step(g, p, f, t, u)]
        assert edge["target"] == cycle[(k+1) % len(cycle)]["source"]
    G = sum(e["growth"] for e in cycle)
    E = sum(e["erosion"] for e in cycle)
    cost = report["weight"]*E-report["allowance"]*G
    assert (G, E, cost) == (report["cycle_growth"], report["cycle_erosion"], report["cycle_cost"])
    assert G > 0 and cost > 0
    divisor = math.gcd(E, G)
    return {"edges": len(cycle), "growth": G, "erosion": E,
            "positive_cost": cost, "next_weight": G//divisor,
            "next_allowance": E//divisor}


def verify_table(report, table):
    raw = table.read_bytes()
    assert len(raw) == 8*N
    H = array.array("Q")
    H.frombytes(raw)
    if sys.byteorder != "little":
        H.byteswap()
    assert min(H) == report["minimum_H"] and max(H) == report["maximum_H"]
    seed = set()
    violated = 0
    maximum_violation = 0
    graph_digest = hashlib.sha256()
    w, A = report["weight"], report["allowance"]
    for old, new, g, er, d, u in edges():
        graph_digest.update(struct.pack("<IIBBBB", old, new, g, er, d, u))
        violation = w*er+H[new]-H[old]-A*g
        if violation > 0:
            violated += 1
            maximum_violation = max(maximum_violation, violation)
        if g == 0 and er == 2:
            seed.add(old)
            assert H[old] >= 2*w
    assert len(seed) == report["seed_count"] and report["seed_ok"]
    assert (violated, maximum_violation) == (report["violated_edges"], report["maximum_violation"])
    if report["status"] == "FEASIBLE":
        assert violated == 0
    return {"table_sha256": sha(table), "model_graph_sha256": graph_digest.hexdigest(),
            "all_edges_checked": 4*N, "seed_states_checked": len(seed),
            "violated_edges": violated, "maximum_violation": maximum_violation,
            "initial_left": H[enc(8, 3, 8, 11)],
            "initial_right": H[enc(8, 5, 13, 13)]}, raw


def pins():
    return {str(p.relative_to(ROOT)): sha(p) for p in [Path(__file__), CPP,
            ROOT/"front_three_cycle_lift.py", ROOT/"front_three_zero_slack.py",
            ROOT/"front_three_zero_slack.json"]}


def compile_search():
    OUT.mkdir(exist_ok=True)
    receipt = OUT/"compile.json"
    if EXE.exists() and receipt.exists():
        old = json.loads(receipt.read_text())
        if old.get("source_sha256") == sha(CPP) and old.get("returncode") == 0:
            assert old["executable_sha256"] == sha(EXE)
            return
    before = sha(CPP)
    started = time.time()
    try:
        r = subprocess.run(["g++", "-O2", "-std=c++17", str(CPP), "-o", str(EXE)],
                           capture_output=True, text=True, timeout=90, preexec_fn=limits)
        report = {"source_sha256": before, "returncode": r.returncode,
                  "wall_seconds": time.time()-started, "stdout": r.stdout, "stderr": r.stderr}
    except subprocess.TimeoutExpired as e:
        report = {"source_sha256": before, "returncode": None, "status": "COMPILE_TIMEOUT",
                  "wall_seconds": time.time()-started, "stdout": str(e.stdout), "stderr": str(e.stderr)}
    assert before == sha(CPP)
    if report["returncode"] == 0:
        report["executable_sha256"] = sha(EXE)
    receipt.write_text(json.dumps(report, indent=2)+"\n")
    assert report["returncode"] == 0, report


def probe(w, A, seconds):
    stem = OUT/f"w{w}_a{A}"
    receipt, table = stem.with_suffix(".json"), stem.with_suffix(".u64le")
    source_pins = pins()
    if receipt.exists():
        report = json.loads(receipt.read_text())
        assert report["source_pins"] == source_pins, "Existing probe pins differ"
        if report.get("independent_verification"):
            assert report["independent_verification"]["table_sha256"] == sha(table)
            return report
        raise RuntimeError(f"Incomplete existing receipt {receipt}; preserve before resuming")
    command = [str(EXE), str(w), str(A), str(seconds), "200000000", str(table)]
    started = time.time()
    report = {"status": "RUNNING", "weight": w, "allowance": A, "command": command,
              "source_pins": source_pins, "resource_limits": {"memory_bytes": 512*1024**2,
              "cpu_soft_seconds": 90, "cpu_hard_seconds": 95,
              "wall_seconds": seconds+15, "update_limit": 200000000, "cpu_count": 1},
              "verification_status": "COMPUTATIONAL; no Lean certificate"}
    receipt.write_text(json.dumps(report, indent=2)+"\n")
    try:
        r = subprocess.run(command, capture_output=True, text=True, timeout=seconds+15,
                           preexec_fn=limits)
        stem.with_suffix(".stdout").write_text(r.stdout)
        stem.with_suffix(".stderr").write_text(r.stderr)
        report.update(returncode=r.returncode, wall_seconds=time.time()-started)
        if r.returncode == 0:
            report.update(json.loads(r.stdout))
        else:
            report["status"] = "PROCESS_FAILURE"
    except subprocess.TimeoutExpired as e:
        report.update(status="PROCESS_WALL_TIMEOUT", returncode=None,
                      wall_seconds=time.time()-started)
        stem.with_suffix(".stdout").write_text(e.stdout.decode() if isinstance(e.stdout, bytes) else e.stdout or "")
        stem.with_suffix(".stderr").write_text(e.stderr.decode() if isinstance(e.stderr, bytes) else e.stderr or "")
    assert source_pins == pins(), "Source changed during probe"
    receipt.write_text(json.dumps(report, indent=2)+"\n")
    if report["returncode"] == 0:
        cycle = verify_cycle(report)
        checked, raw = verify_table(report, table)
        report["independent_verification"] = checked
        report["independent_cycle_verification"] = cycle
        receipt.write_text(json.dumps(report, indent=2)+"\n")
        packed = {"status": "COMPUTATIONAL EXACT TABLE; Lean certificate pending",
                  "weight": w, "allowance": A, "source_pins": source_pins,
                  "encoding": "zlib+base64 of unsigned little-endian 64-bit values in enc(a,p,f,t) order",
                  "shape": [18, 19, 19, 19], "outer_index_offset": 1,
                  "table_sha256": sha(table), "potential_zlib_base64": base64.b64encode(zlib.compress(raw, 9)).decode()}
        stem.with_suffix(".compressed.json").write_text(json.dumps(packed, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items() if k not in ["cycle", "source_pins", "command"]}), flush=True)
    return report


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--weight", type=int, default=3)
    parser.add_argument("--allowance", type=int, default=7)
    parser.add_argument("--seconds", type=float, default=30)
    parser.add_argument("--max-probes", type=int, default=12)
    args = parser.parse_args()
    compile_search()
    w, A = args.weight, args.allowance
    probes = []
    previous_cycle = None
    for _ in range(args.max_probes):
        report = probe(w, A, args.seconds)
        probes.append({"weight": w, "allowance": A, "status": report["status"],
                       "receipt": str((OUT/f"w{w}_a{A}.json").relative_to(ROOT))})
        summary = {"status": report["status"], "probes": probes,
                   "best_current_weight": w, "best_current_allowance": A,
                   "verification_status": "EXACT COMPUTATIONAL EVIDENCE; not Lean-verified",
                   "matching_cycle_receipt": previous_cycle if report["status"] == "FEASIBLE" else None}
        (ROOT/"front_three_exact_potential_summary.json").write_text(json.dumps(summary, indent=2)+"\n")
        if report["status"] != "POSITIVE_CYCLE":
            break
        cycle = report["independent_cycle_verification"]
        wnew, Anew = cycle["next_weight"], cycle["next_allowance"]
        assert Anew*w > A*wnew
        assert 7*Anew < 17*wnew, "Cycle contradicts pinned acyclic 7/17 tight graph"
        previous_cycle = probes[-1]["receipt"]
        w, A = wnew, Anew


if __name__ == "__main__":
    main()
