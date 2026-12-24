#!/usr/bin/env python3
"""Audit stored records only. Never import or execute the trajectory model."""
import ast
import collections
import gzip
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
PRIOR = ROOT / "evidence/NineteenLiteralScan"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    summary_path = OUT / "summary.json"
    archive_path = OUT / "trajectories.jsonl.gz"
    script_path = OUT / "explore_two_prefix.py"
    prior_path = PRIOR / "exploratory_results.json"
    prior_script = PRIOR / "explore.py"
    summary = json.loads(summary_path.read_text())
    prior_text = prior_path.read_text()
    prior = json.loads(prior_text)
    failures = []

    def check(condition, label, details=None):
        if not condition:
            failures.append({"check": label, "details": details})

    prior_map = {(r["x"], r["t"]): r for r in prior["scans"]}
    check(len(prior["scans"]) == len(prior_map) == 1444, "prior_1444_unique")
    check(set(prior_map) == {(a,t) for a in range(19) for t in range(76)},
          "prior_complete_domain")
    decoder = json.JSONDecoder()
    marker = '"scans":['
    cursor = prior_text.index(marker) + len(marker)
    prior_verbatim = {}
    while prior_text[cursor] != "]":
        item, end = decoder.raw_decode(prior_text, cursor)
        prior_verbatim[item["x"], item["t"]] = prior_text[cursor:end]
        cursor = end + (prior_text[end] == ",")

    # Parse only the pinned static frame literals; do not execute model functions.
    frame_path = ROOT / "lean/P196/N76WidthFourExclusion/WidthFourFrames.lean"
    frame_text = frame_path.read_text()
    body = frame_text.split("def frames : List Frame := [", 1)[1].split("\n]", 1)[0]
    frames = []
    fields_expected = {"lowIn", "highIn", "move", "lowHead0", "highLeft0",
                       "highRight0", "prefix0", "suffix0", "lowHead1", "highLeft1",
                       "highRight1", "prefix1", "suffix1", "targetLeft", "targetRight"}
    for raw in re.findall(r"\{([^{}]+)\}", body):
        fields = {k: ast.literal_eval(v.replace("true", "True").replace("false", "False"))
                  for k, v in re.findall(r"(\w+)\s*:=\s*(\[[^\]]*\]|true|false|\d+)", raw)}
        check(set(fields) == fields_expected, "frame_field_set", len(frames))
        frames.append(fields)
    check(len(frames) == 76 and frames == prior["frames"], "exact_stored_frame_table")

    raw_hash = hashlib.sha256()
    raw_bytes = 0
    lines = 0
    seen = set()
    counts = collections.Counter()
    histogram = collections.Counter()
    terminal_failures = collections.Counter()
    trace_edges = 0
    maximum = -1
    longest = []
    survivors = []
    longest_terminal = None
    header = None
    check_names = {"bounded_source", "high_guard", "whole_window", "low_guard"}

    with gzip.open(archive_path, "rb") as stream:
        for line in stream:
            raw_hash.update(line)
            raw_bytes += len(line)
            lines += 1
            check(line.endswith(b"\n"), "jsonl_newline", lines)
            text = line.decode("utf-8")
            record = json.loads(text)
            if lines == 1:
                header = record
                check(header["kind"] == "header", "first_record_header")
                continue
            a, b, t = record["a"], record["b"], record["t"]
            key = a, b, t
            index = lines - 2
            expected_key = index // (19*76), (index // 76) % 19, index % 76
            check(record["kind"] == "trajectory", "record_kind", key)
            check(key == expected_key, "complete_lexicographic_order", key)
            check(key not in seen, "unique_triple", key)
            check(0 <= a < 19 and 0 <= b < 19 and 0 <= t < 76, "triple_bounds", key)
            seen.add(key)
            result = record["result"]
            if b == 9:
                check(record["origin"] == "REUSED_EXISTING_NINETEEN_TAIL_RECORD",
                      "reuse_origin", key)
                check(result == prior_map[a,t], "complete_old_record_equality", key)
                pos = text.index('"result":') + len('"result":')
                _, end = decoder.raw_decode(text, pos)
                check(text[pos:end] == prior_verbatim[a,t], "verbatim_old_object_bytes", key)
                counts["reused"] += 1
            else:
                check(record["origin"] == "NEW_ORIGINAL_TRANSITION_TRAJECTORY",
                      "new_origin", key)
                counts["new"] += 1
            trace = result["trace"]
            n = result["accepted_steps"]
            check(type(n) is int and 0 <= n <= 228, "accepted_steps_range", key)
            check(trace[0]["row"] == [a,b] + [9]*18, "exact_initial_full_word", key)
            check(type(result["survives"]) is bool, "boolean_survivor_flag", key)
            if result["survives"]:
                survivors.append({"a":a, "b":b, "t":t,
                                  "returns":result["returns"], "endpoint":result["endpoint"]})
                check(n == len(trace) == 228, "surviving_trace_length", key)
            else:
                check(n < 228 and result["failed_edge"] == n and len(trace) == n+1,
                      "rejected_trace_length_and_failure_index", key)
                check("endpoint" not in result and "returns" not in result,
                      "no_return_claim_on_rejection", key)
            for i, edge in enumerate(trace):
                trace_edges += 1
                phase = (t+i) % 76
                f = frames[phase]
                checks = edge["checks"]
                check(edge["phase"] == phase, "phase_progression", (key,i))
                check(len(edge["row"]) == 20 and
                      all(type(v) is int and v >= 0 for v in edge["row"]),
                      "stored_full_natural_row", (key,i))
                check(edge["carry"] in [0,1] and edge["reverse_exit"] in [0,1],
                      "stored_carry_bit_range", (key,i))
                check(set(checks) == check_names and all(type(v) is bool for v in checks.values()),
                      "exact_guard_record_fields", (key,i))
                check(checks["bounded_source"] == all(0 <= v <= 18 for v in edge["row"]+[9,9]),
                      "stored_source_bound_flag", (key,i))
                check(checks["high_guard"] == f["prefix0" if edge["reverse_exit"] == 0 else "prefix1"],
                      "stored_high_guard_lookup", (key,i))
                check(checks["low_guard"] is True, "original_left_frame_suffix_true", (key,i))
                check(checks["whole_window"] == (edge["window"] == edge["expected"]),
                      "stored_whole_window_flag", (key,i))
                crop = len(f["targetLeft"])
                next_stored = edge["window"][crop:crop+20]
                expected = f["targetLeft"] + next_stored + [9,9] + [9]*len(f["targetRight"])
                check(edge["expected"] == expected, "stored_crop_and_complete_target_word", (key,i))
                if i+1 < len(trace):
                    check(trace[i+1]["row"] == next_stored, "stored_trace_continuity", (key,i))
                should_accept = result["survives"] or i < n
                check(all(checks.values()) == should_accept, "acceptance_flags_and_first_failure", (key,i))
            if not result["survives"]:
                names = tuple(k for k in sorted(check_names) if not trace[-1]["checks"][k])
                terminal_failures[" + ".join(names)] += 1
            histogram[n] += 1
            if n > maximum:
                maximum = n
                longest = []
            if n == maximum:
                longest.append({"a":a,"b":b,"t":t})
                longest_terminal = {"phase":trace[-1]["phase"],
                                    "failed_edge":result.get("failed_edge"),
                                    "checks":trace[-1]["checks"],
                                    "window":trace[-1]["window"],
                                    "expected":trace[-1]["expected"]}

    check(lines == 27437 and len(seen) == 27436, "all_27436_records")
    check(seen == {(a,b,t) for a in range(19) for b in range(19) for t in range(76)},
          "complete_product_domain")
    check(dict(counts) == {"new":25992,"reused":1444}, "exact_new_reused_counts")
    check(maximum == 22 and longest == [{"a":2,"b":18,"t":23}], "exact_unique_maximum")
    check(survivors == [], "no_stored_survivors")
    check(header["horizon"] == 228 and header["start_count"] == 27436, "header_scope")
    for k,v in header.items():
        if k != "kind":
            check(summary[k] == v, "summary_header_consistency", k)
    check(summary["kind"] == "summary", "summary_kind")
    check(summary["accepted_step_histogram"] == {str(k):v for k,v in sorted(histogram.items())},
          "summary_histogram")
    for k,v in {"reused_count":1444,"new_count":25992,"survivors":survivors,
                "survivor_count":len(survivors),"returning_count":0,
                "maximum_accepted_steps":maximum,"longest_starts":longest,
                "raw_sha256":raw_hash.hexdigest(),"raw_bytes":raw_bytes,
                "compressed_sha256":sha(archive_path),"compressed_bytes":archive_path.stat().st_size}.items():
        check(summary[k] == v, "summary_derived_field", k)
    check(header["script_sha256"] == sha(script_path), "scan_script_hash")
    check(header["original_script_sha256"] == sha(prior_script) == prior["script_sha256"],
          "original_script_hash")
    check(header["original_result_sha256"] == sha(prior_path), "original_result_whole_byte_hash")
    check(header["original_inputs"] == prior["inputs"], "original_input_bindings_unchanged")
    inputs = []
    for item in header["original_inputs"]:
        p = ROOT / "lean" / item["path"]
        actual = sha(p)
        check(actual == item["sha256"], "original_lean_source_hash", item["path"])
        inputs.append({"path":str(p),"sha256":actual})
    for item in header["paired_lean_sources"]:
        p = ROOT / item["path"]
        actual = sha(p)
        check(actual == item["sha256"], "paired_lean_source_hash", item["path"])
        inputs.append({"path":str(p),"sha256":actual})

    report = {
        "status":"PASS_STORED_EVIDENCE_ONLY" if not failures else "FAIL_STORED_EVIDENCE_AUDIT",
        "reviewer":"/root/boundary_converse", "dynamics_recomputed":False,
        "model_imported_or_executed":False, "native_invocations":0,
        "is_lean_certificate":False,
        "command":"python3 lean-work/evidence/EighteenLiteralScan/audit_stored_evidence.py",
        "audit_script_sha256":sha(Path(__file__)),
        "artifacts":[{"path":str(p),"sha256":sha(p),"bytes":p.stat().st_size}
                     for p in [archive_path,summary_path,script_path,prior_path,prior_script]],
        "raw_jsonl_sha256":raw_hash.hexdigest(), "raw_jsonl_bytes":raw_bytes,
        "line_count":lines, "unique_triples":len(seen), "new_records":counts["new"],
        "verbatim_reused_records":counts["reused"], "stored_edge_records_checked":trace_edges,
        "maximum_accepted_steps":maximum,"longest_starts":longest,
        "longest_terminal_record":longest_terminal,"survivors":survivors,
        "accepted_step_histogram":dict(sorted(histogram.items())),
        "terminal_failure_patterns":dict(sorted(terminal_failures.items())),
        "source_hash_bindings":inputs,"failure_count":len(failures),"failures":failures,
        "scope":"Checks coverage, byte identities, exact reuse, source bindings, stored fields and trace continuity. Carry arithmetic and output-window generation were not recomputed; no equivalence theorem between Python and Lean is claimed."
    }
    (OUT / "independent_stored_scan_review.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({k:report[k] for k in ["status","failure_count","unique_triples","new_records",
                    "verbatim_reused_records","stored_edge_records_checked","maximum_accepted_steps",
                    "longest_starts","raw_jsonl_sha256","raw_jsonl_bytes"]},indent=2))
    if failures:
        print(json.dumps(failures[:10],indent=2))
        raise SystemExit(1)


if __name__ == "__main__":
    main()
