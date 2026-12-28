#!/usr/bin/env python3
"""Bounded exact-model search for one full original Right228 returning cap.
A solver result is diagnostic. Only a separately kernel-checked generated
Lean witness may establish existence. UNSAT is never an accepted theorem.
"""
import argparse
import gc
import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import sys
import time

EXPECTED_FRAME_SHA256 = "5e22011fc694a89fca3e860466dfaee0aab3c0bdc31af5da09a71ccc8f8dc2bb"
EXPECTED_Z3_PACKAGE_VERSION = "5.5.0.0"
EXPECTED_RANK_FILTER_SHA256 = "3661ca20ed55ba5d8e0f7aff305d18a22689cc5ae28425423159978b3b429179"
BV_BITS = 6
WIDTHS = (6, 8, 12, 16, 24, 32, 48, 64)


def save_json(path, obj):
    text = json.dumps(obj, indent=2, sort_keys=True) + "\n"
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(text, encoding="utf-8")
    temporary.replace(path)
    return hashlib.sha256(text.encode()).hexdigest()


def limits():
    if hasattr(os, "sched_getaffinity"):
        allowed = os.sched_getaffinity(0)
        os.sched_setaffinity(0, {min(allowed)})
    resource.setrlimit(resource.RLIMIT_CPU, (900, 905))
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    signal.alarm(1100)


def scan(word, carry):
    digits = []
    for value in word:
        value += carry
        digits.append(value % 10)
        carry = value // 10
    return digits, carry


def concrete_step(t, word, data):
    f = data["frames"][t % 76]
    u = data["cycle"][t % 6]
    v = data["cycle"][(t + 1) % 6]
    c, d = u // 10, (u + u // 10) % 10
    q = [u, u] + word
    if any(type(x) is not int or not 0 <= x <= 18 for x in q):
        return None
    low, lo = scan(q, c)
    high, _ = scan(list(reversed(q)), f["highIn"])
    if not f["suffix0" if lo == 0 else "suffix1"]:
        return None
    low += f["lowHead0" if lo == 0 else "lowHead1"]
    high = [d] * len(f["highLeft0"]) + list(reversed(high))
    high += f["highRight0" if lo == 0 else "highRight1"]
    output = [a + b for a, b in zip(low, high)]
    left = [v] * len(f["targetLeft"]) + [v, v]
    right = f["targetRight"]
    if output[:len(left)] != left:
        return None
    if (output[-len(right):] if right else []) != right:
        return None
    return output[len(left):len(output)-len(right) if right else None]


def verify_rows(rows, width, data):
    if len(rows) != 228 or any(len(row) != width for row in rows):
        raise ValueError("Wrong row count or width")
    for t, row in enumerate(rows):
        if concrete_step(t, row, data) != rows[(t + 1) % 228]:
            raise ValueError("Full physical acceptance failed at original phase " + str(t))
    return {"complete_edges": 228, "closing_edge_227_to_0": True,
            "independent_rows": 228, "forced_half_period_identification": False}


def lean_source(rows):
    literal = "[\n" + ",\n".join("  [" + ",".join(map(str, r)) + "]" for r in rows) + "]"
    return """import P196.UniformCapGluing.SixChecker
import P196.UniformCapGluing.RightPeriodSplit

/-! Candidate full returning right cap, generated from an untrusted search.
The complete physical certificate below must compile and replay independently.
No actual196 entry or P196 conclusion is claimed by this witness. -/
namespace N76Right228SearchWitness
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 64000000

def capRows : List (List Nat) := """ + literal + """

def candidateRow (t : Nat) : List Nat := capRows.getD (t%228) []

private theorem cap_certificate :
    capRows.length=228 ∧
    ∀ i : Fin 228,
      let t := i.val
      let u := sixValue 0 t
      let v := sixValue 0 ((t+1)%228)
      acceptB
        (rightFrame (tableFrame (t%76)) (sixCarry 0 t) (sixDigit 0 t) v)
        ([u,u]++candidateRow t)
        ([v,v]++candidateRow ((t+1)%228))=true := by
  decide +kernel

theorem right228_candidate : Right228 candidateRow 0 := by
  intro t ht
  exact (N76UniformCapGluing.acceptB_iff _ _ _).mp
    (cap_certificate.2 (⟨t,ht⟩ : Fin 228))

theorem exists_returning_right_cap : ∃ R : Nat → List Nat, Right228 R 0 :=
  ⟨candidateRow,right228_candidate⟩

#print axioms right228_candidate
#print axioms exists_returning_right_cap
end N76Right228SearchWitness
"""


def solve_width(width, data, rank_filters, timeout_ms, output):
    import z3
    ctx = z3.Context()
    solver = z3.SolverFor("QF_BV", ctx=ctx)
    solver.set(timeout=timeout_ms, random_seed=196)
    rows = [[z3.BitVec("r_{}_{}".format(t, i), BV_BITS, ctx=ctx)
             for i in range(width)] for t in range(228)]
    for row in rows:
        for x in row:
            solver.add(z3.ULE(x, 18))
    for t, allowed in enumerate(rank_filters["allowed_pairs"]):
        solver.add(z3.Or(*[z3.And(rows[t][0] == a, rows[t][1] == b)
                           for a, b in allowed]))
    for t in range(228):
        f = data["frames"][t % 76]
        u = data["cycle"][t % 6]
        v = data["cycle"][(t + 1) % 6]
        d = (u + u // 10) % 10
        q = [u, u] + rows[t]
        n = len(q)
        lo = [z3.BitVec("lo_{}_{}".format(t, j), BV_BITS, ctx=ctx) for j in range(n + 1)]
        hi = [z3.BitVec("hi_{}_{}".format(t, j), BV_BITS, ctx=ctx) for j in range(n + 1)]
        solver.add(lo[0] == u // 10, hi[n] == f["highIn"])
        for k in lo + hi:
            solver.add(z3.ULE(k, 1))
        low = [q[j] + lo[j] - 10 * lo[j + 1] for j in range(n)]
        high = [q[j] + hi[j + 1] - 10 * hi[j] for j in range(n)]
        for digit in low + high:
            solver.add(z3.ULE(digit, 9))
        target = [v] * len(f["targetLeft"]) + [v, v]
        target += rows[(t + 1) % 228] + f["targetRight"]
        alternatives = []
        for last in (0, 1):
            if not f["suffix" + str(last)]:
                continue
            lower = low + f["lowHead" + str(last)]
            upper = [d] * len(f["highLeft0"]) + high
            upper += f["highRight" + str(last)]
            size = min(len(lower), len(upper))
            if size != len(target):
                continue
            equations = [lower[j] + upper[j] == target[j] for j in range(size)]
            alternatives.append(z3.And(lo[n] == last, *equations))
        solver.add(z3.Or(*alternatives) if alternatives else z3.BoolVal(False, ctx=ctx))
    width_output = output / ("width_" + str(width))
    width_output.mkdir(parents=False, exist_ok=False)
    smt = solver.to_smt2()
    (width_output / "original_query.smt2").write_text(smt, encoding="utf-8")
    query_sha256 = hashlib.sha256(smt.encode()).hexdigest()
    save_json(width_output / "invocation_intent.json", {
        "status": "INTENDED_NOT_YET_INVOKED", "width": width, "rotation": 0,
        "independent_rows": 228, "query_sha256": query_sha256,
        "frame_sha256": EXPECTED_FRAME_SHA256,
        "timeout_ms": timeout_ms, "solver_package": EXPECTED_Z3_PACKAGE_VERSION,
        "accepted_Lean_claim": False,
    })
    built = time.monotonic()
    result = solver.check()
    elapsed = time.monotonic() - built
    save_json(width_output / "observed_answer.json", {
        "check_result": str(result), "check_seconds": elapsed,
        "query_sha256": query_sha256, "accepted_Lean_claim": False,
    })
    record = {
        "width": width, "rotation": 0, "row_count": 228,
        "check_result": str(result), "check_seconds": elapsed,
        "constraint_count": len(solver.assertions()),
        "query_sha256": query_sha256,
        "scope": "All full original right frames, including227-to0; no half-period quotient",
        "encoding": "QF_BV unsigned6 with exact finite carry bounds",
        "rank_filter_sha256": EXPECTED_RANK_FILTER_SHA256,
        "rank_filter_endpoint": rank_filters["rank_endpoint"]["name"],
        "accepted_Lean_claim": False,
        "statistics": str(solver.statistics()),
    }
    if result == z3.sat:
        model = solver.model()
        raw_model = model.sexpr() + "\n"
        (width_output / "raw_model.txt").write_text(raw_model, encoding="utf-8")
        record["raw_model_sha256"] = hashlib.sha256(raw_model.encode()).hexdigest()
        answer = [[model.eval(x, model_completion=True).as_long() for x in row] for row in rows]
        record["unverified_candidate_sha256"] = save_json(
            width_output / "unverified_candidate_rows.json", answer)
        record["concrete_verification"] = verify_rows(answer, width, data)
        save_json(width_output / "concrete_verification.json", record["concrete_verification"])
        record["candidate_sha256"] = save_json(output / "candidate_rows.json", answer)
        lean = lean_source(answer)
        (output / "Right228SearchWitness.lean").write_text(lean, encoding="utf-8")
        record["uncompiled_lean_source_sha256"] = hashlib.sha256(lean.encode()).hexdigest()
        record["candidate"] = answer
    elif result == z3.unknown:
        record["reason_unknown"] = solver.reason_unknown()
    else:
        record["qualification"] = "Untrusted finite-width UNSAT diagnostic, not a Lean result"
    return record


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--frames", required=True)
    parser.add_argument("--ranks", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--timeout-ms", type=int, default=70000)
    args = parser.parse_args()
    if not 1 <= args.timeout_ms <= 120000:
        raise ValueError("Per-width timeout outside fixed allowed range")
    limits()
    frame_bytes = Path(args.frames).read_bytes()
    if hashlib.sha256(frame_bytes).hexdigest() != EXPECTED_FRAME_SHA256:
        raise ValueError("Frame input identity mismatch")
    data = json.loads(frame_bytes)
    if data["period"] != 228 or data["rotation"] != 0 or len(data["frames"]) != 76:
        raise ValueError("Wrong original-clock data")
    rank_bytes = Path(args.ranks).read_bytes()
    if hashlib.sha256(rank_bytes).hexdigest() != EXPECTED_RANK_FILTER_SHA256:
        raise ValueError("Rank filter input identity mismatch")
    rank_filters = json.loads(rank_bytes)
    if (rank_filters["period"] != 228 or rank_filters["rotation"] != 0 or
            rank_filters["minimum_width"] != 3 or len(rank_filters["allowed_pairs"]) != 228):
        raise ValueError("Wrong original-clock rank filters")
    for allowed in rank_filters["allowed_pairs"]:
        if (not allowed or len({tuple(p) for p in allowed}) != len(allowed) or
                any(len(p) != 2 or any(type(x) is not int or not 0 <= x <= 18 for x in p)
                    for p in allowed)):
            raise ValueError("Invalid bounded rank pair list")
    output = Path(args.output)
    output.mkdir(parents=True, exist_ok=True)
    summary_path = output / "search_summary.json"
    if summary_path.exists():
        raise ValueError("Refusing a repeated search in an existing output directory")
    import importlib.metadata
    installed = importlib.metadata.version("z3-solver")
    if installed != EXPECTED_Z3_PACKAGE_VERSION:
        raise ValueError("Unexpected solver package version: " + installed)
    summary = {
        "schema": "p196.full_right228.rank_pruned_bv_search.v2",
        "status": "RUNNING", "solver_package": "z3-solver", "solver_version": installed,
        "frame_sha256": EXPECTED_FRAME_SHA256, "widths": list(WIDTHS),
        "encoding": "QF_BV unsigned6", "rank_filter_sha256": EXPECTED_RANK_FILTER_SHA256,
        "rank_endpoint": rank_filters["rank_endpoint"]["name"],
        "rank_acceptance_precondition": "Exact source theorem must pass native acceptance before this hosted query",
        "limits": {"cpu_seconds": 900, "wall_seconds": 1100, "memory_bytes": 8 * 1024**3,
                   "cpu_affinity_count": 1, "per_width_timeout_ms": args.timeout_ms},
        "acceptance": "Diagnostic only until a generated literal witness passes Lean kernel replay",
        "queries": [], "P196_decided": False,
    }
    save_json(summary_path, summary)
    start = time.monotonic()
    for width in WIDTHS:
        record = solve_width(width, data, rank_filters, args.timeout_ms, output)
        summary["queries"].append(record)
        summary["elapsed_seconds"] = time.monotonic() - start
        if record["check_result"] == "sat":
            summary["status"] = "CANDIDATE_FULL_RIGHT_CAP_FOUND_LEAN_PENDING"
        save_json(summary_path, summary)
        print(json.dumps({k: v for k, v in record.items()
                          if k not in ("candidate", "statistics")}, sort_keys=True), flush=True)
        if record["check_result"] == "sat":
            print(json.dumps({"event": "candidate_rows", "width": width,
                              "rows": record["candidate"]}, sort_keys=True), flush=True)
            print(json.dumps({"event": "candidate_lean_source",
                              "source": lean_source(record["candidate"])}, sort_keys=True), flush=True)
            break
        gc.collect()
    if summary["status"] == "RUNNING":
        summary["status"] = "NO_CANDIDATE_IN_COMPLETED_BOUNDED_QUERIES_NO_UNIVERSAL_CLAIM"
    summary["elapsed_seconds"] = time.monotonic() - start
    save_json(summary_path, summary)
    print(json.dumps({"status": summary["status"], "queries": len(summary["queries"]),
                      "P196_decided": False}, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
