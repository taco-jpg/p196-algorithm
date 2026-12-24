#!/usr/bin/env python3
"""Bind saved actions19912..19975 to exact CNF/LRAT bytes without proof search.

Preserves raw literals, ordered hints, and deletion-aware trace positions.
No SAT, RUP propagation, Lean, or checker execution occurs here.
"""
import argparse
import hashlib
import json
from pathlib import Path

CNF_HASH = "39e12842170f5c347992a5159eb34a86fb179af99d4116d331a51ac3b61b8529"
LRAT_HASH = "9223b267a2d1dcdabe02bb3c701346f66579d0ee0d92fad1ea7586a5100c44c1"
ACTION_HASH = "ec56474d1b74891c95d03c8e26dbd74477849fc979c87b1267533b45a17ddc60"
NINITIAL, FIRST, LAST = 19462, 19912, 19975

def sha(b):
    return hashlib.sha256(b).hexdigest()

def need(ok, message):
    if not ok:
        raise ValueError(message)

def encoded(x):
    return (json.dumps(x, sort_keys=True, indent=2) + "\n").encode()

def parse_cnf(raw):
    header, clause, clauses = None, [], []
    for line in raw.decode("ascii").splitlines():
        words = line.split()
        if not words or words[0] == "c":
            continue
        if words[0] == "p":
            need(header is None and len(words) == 4 and words[1] == "cnf", "Bad CNF header")
            header = (int(words[2]), int(words[3]))
            continue
        need(header is not None, "Missing CNF header")
        for v in map(int, words):
            if v == 0:
                clauses.append(clause)
                clause = []
            else:
                need(abs(v) <= header[0], "CNF variable outside bounds")
                clause.append(v)
    need(not clause and header == (12063, NINITIAL), "CNF dimensions/termination mismatch")
    need(len(clauses) == NINITIAL, "CNF clause count mismatch")
    return clauses

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--input-dir", type=Path,
                    default=Path("/workspace/scratch/4afafa01ec65/rup19592_19719/data"))
    ap.add_argument("--output-dir", type=Path, default=Path("/tmp/p196-r60-bindings/data"))
    args = ap.parse_args()
    inp, out = args.input_dir.resolve(), args.output_dir.resolve()
    cb = (inp / "rebased_core.cnf").read_bytes()
    lb = (inp / "rebased_core.lrat").read_bytes()
    need(sha(cb) == CNF_HASH and sha(lb) == LRAT_HASH, "Input hash mismatch")
    original = parse_cnf(cb)
    clauses = {i + 1: c for i, c in enumerate(original)}
    live = set(clauses)
    actions, records = [], []
    additions = deletions = deleted_ids = 0
    for line_no, raw_line in enumerate(lb.decode("ascii").splitlines(), 1):
        words = raw_line.split()
        if not words or words[0] == "c":
            continue
        need(len(words) >= 3, "Truncated LRAT action")
        ident = int(words[0])
        if words[1] == "d":
            need(words[-1] == "0", "Unterminated LRAT deletion")
            ids = list(map(int, words[2:-1]))
            need(all(i > 0 for i in ids), "Invalid deletion identifier")
            actions.append({"kind": "del", "ids": ids})
            live.difference_update(ids)
            deletions += 1
            deleted_ids += len(ids)
            continue
        ints = list(map(int, words))
        z = ints.index(0, 1)
        need(ints[-1] == 0 and ints.count(0) == 2, "Invalid LRAT clause/hint separators")
        learned, hints = ints[1:z], ints[z + 1:-1]
        need(ident == NINITIAL + additions + 1, "Nonsequential learned action ID")
        need(all(0 < h < ident and h in clauses for h in hints), "Invalid saved hint")
        need(all(abs(v) <= 12063 for v in learned), "Learned variable outside bounds")
        action = {"kind": "rup" if learned else "empty", "id": ident,
                  "clause": learned, "hints": hints}
        if FIRST <= ident <= LAST:
            need(all(h in live for h in hints), "Selected hint is inactive")
            records.append({
                "saved_id": ident, "learned_index": additions,
                "global_clause_index": ident - 1,
                "trace_position_zero_based": len(actions), "lrat_line_one_based": line_no,
                "prior_deletion_records": deletions, "prior_deleted_identifiers": deleted_ids,
                "raw_trace_line": raw_line,
                "raw_trace_line_sha256": sha((raw_line + "\n").encode()),
                "learned_clause": learned, "saved_hints": hints,
                "saved_hint_indices": [h - 1 for h in hints],
                "hint_kinds": ["initial" if h <= NINITIAL else "learned" for h in hints],
                "hint_clauses": [clauses[h] for h in hints],
                "all_hints_active_at_action": True,
                "all_hint_indices_strictly_prior": all(h - 1 < NINITIAL + additions for h in hints),
            })
        actions.append(action)
        clauses[ident] = learned
        live.add(ident)
        additions += 1
    normalized = json.dumps(actions, separators=(",", ":")).encode()
    need(sha(normalized) == ACTION_HASH, "Normalized action digest mismatch")
    need(len(actions) == 22118 and additions == 11649, "Full action counts mismatch")
    need(actions[-1]["kind"] == "empty", "Expected final empty action")
    need([r["saved_id"] for r in records] == list(range(FIRST, LAST + 1)), "Selected ID coverage mismatch")
    need([r["learned_index"] for r in records] == list(range(449, 513)), "Selected index mismatch")
    need(all(k == "initial" for r in records for k in r["hint_kinds"]), "Noninitial selected hint")
    unique_hints = sorted({h for r in records for h in r["saved_hints"]})
    summary = {
        "selected_actions": len(records), "saved_id_range": [FIRST, LAST],
        "learned_index_range": [449, 512],
        "trace_position_range_zero_based": [records[0]["trace_position_zero_based"], records[-1]["trace_position_zero_based"]],
        "hint_occurrences": sum(len(r["saved_hints"]) for r in records),
        "distinct_hint_ids": len(unique_hints), "distinct_hint_id_range": [unique_hints[0], unique_hints[-1]],
        "all_selected_hints_initial": True, "all_selected_hints_active": True,
        "all_selected_hint_indices_strictly_prior": True,
    }
    result = {
        "schema": "p196-r60-independent-saved-bindings-v1",
        "scope": "Exact syntax and input correspondence only; no local UNSAT proof or solver.",
        "original_input_commit": "ee10fb7f271492b4dd714b695bf6c35349e1a3e5",
        "original_input_prefix": "reproduction/actual196_saved_direct22_41ada/extraction/results/",
        "inputs": [
            {"path": str(inp / "rebased_core.cnf"), "bytes": len(cb), "sha256": CNF_HASH},
            {"path": str(inp / "rebased_core.lrat"), "bytes": len(lb), "sha256": LRAT_HASH}],
        "normalized_actions": {"encoding": "UTF-8 JSON separators(',',':') without newline",
                               "sha256": sha(normalized), "bytes": len(normalized), "count": len(actions),
                               "learned_count": additions, "deletion_record_count": deletions,
                               "deleted_identifier_count": deleted_ids},
        "summary": summary, "initial_hint_ids": unique_hints,
        "unique_initial_hint_clauses": {str(h): original[h - 1] for h in unique_hints},
        "records": records,
    }
    out.mkdir(parents=True, exist_ok=True)
    target = out / "selected64_independent.json"
    data = encoded(result)
    target.write_bytes(data)
    script = Path(__file__).resolve()
    receipt = {
        "status": "EXACT_EXTRACTION_PASS",
        "script": {"path": str(script), "bytes": script.stat().st_size, "sha256": sha(script.read_bytes())},
        "output": {"path": str(target), "bytes": len(data), "sha256": sha(data)},
        "command": ["python3", str(script), "--input-dir", str(inp), "--output-dir", str(out)],
        "summary": summary, "lean_compiler_invocations": 0, "solver_invocations": 0,
        "rup_propagation_invocations": 0,
    }
    (out / "selected64_independent_receipt.json").write_bytes(encoded(receipt))
    print(json.dumps(receipt, indent=2))

if __name__ == "__main__":
    main()
