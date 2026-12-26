#!/usr/bin/env python3
"""Create the incremental static-review utility without running it."""
import ast
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent
prior_path = BASE / "frontier_third65_partial_data_review/verify_saved_partial.py"
prior = prior_path.read_text()
current = prior
operations = []

def pin(text):
    raw = text.encode() if isinstance(text, str) else text
    return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            "bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}

def replace(label, before, after):
    global current
    assert current.count(before) == 1, label
    current = current.replace(before, after, 1)
    operations.append({"label":label,"before":before,"after":after})

assert pin(prior)["git_blob"] == "436100ae8b295d4bbaba336f2d464778ffa5474b"
replace("incremental_paths", '''ORIGINAL = BASE / "root_third65_reopening_execution"
PREPARATION = BASE / "root_third65_reopening_preparation"
REVIEW = BASE / "frontier_third65_reopening_source_review"''', '''ORIGINAL = BASE / "root_third65_resume_execution"
PREPARATION = BASE / "root_third65_resume_preparation"
REVIEW = BASE / "frontier_third65_resume_source_review"
PRIOR_REVIEW = BASE / "frontier_third65_partial_data_review"''')
replace("current_host_and_prior_qualification", '''check("host_failure_qualification_unchanged", host["outcome"] == "RAW_RESULT_RETAINED_PROCESS_OR_HOST_FAILURE" and host["kill_reason"] == "RSS_UNOBSERVABLE")''', '''check("current_partial_host_qualification", host["outcome"] == "PARTIAL_COMPLETED_MEMO_RETAINED" and host["kill_reason"] is None and host["host_error"] is None)
prior_host_path = BASE / "root_third65_reopening_execution/HOST_RECEIPT.json"
prior_host = load(prior_host_path)
check("prior_host_exact_bytes", pin(prior_host_path.read_bytes()) == {"git_blob":"e00be94ce1424659187786bc2ded8694da7987e5","bytes":4583,"sha256":"f017620b14083592124d28b06d5d0de911cd4ae151bdebb658c732af16f5bd2f"})
check("prior_rss_failure_preserved", prior_host["outcome"] == "RAW_RESULT_RETAINED_PROCESS_OR_HOST_FAILURE" and prior_host["kill_reason"] == "RSS_UNOBSERVABLE")
prior_report = load(PRIOR_REVIEW/"REVIEW.json")
prior_comparison = load(PRIOR_REVIEW/"COMPARISON.json")
check("exact_prior_data_review", pin((PRIOR_REVIEW/"REVIEW.json").read_bytes()) == boundary["prior_data_review"])
check("exact_prior_data_comparison", pin((PRIOR_REVIEW/"COMPARISON.json").read_bytes()) == boundary["prior_data_comparison"])
check("prior965_prefix_proof_reused", prior_comparison["checks_by_category"]["965_completed_active_candidates"] == 1 and prior_comparison["checks_by_category"]["interrupted_candidate_unrecorded"] == 1)
check("current_control_peer_bound", host["driver_review"] == query_started["driver_review"] == lock["driver_review"] == boundary["control_peer"]["git_blob"])
check("current_monitor_identity", host["monitor_source"] == host_auth["monitor_source"] == {"git_blob":"8226262e772634ba93e89bcb3028e6d36ff04c6a","bytes":13332,"sha256":"fc95593b981dd8fad5b274f9f13d148b804132508b20eac578d7091359c2fa23"})
check("current_worker_identity", lock["worker_pin"] == host_auth["worker"] == {"git_blob":"defdb34f94b90656f6c5d852e9d5f2ab3cfbdb89","bytes":7401,"sha256":"dbd0c66acea1f07dee3553b509acde41f5cabc4fb6fe271bce3c6cb4a83f6c4b"})
check("current_bindings_identity", host_auth["bindings"] == {"git_blob":"5d415d72c1a070949c45b78e632709446209f9be","bytes":5624,"sha256":"2e06ac9a4ebe2bf4cd74486e44b00dbb5a01474900178677952c1139af6b633e"})''')
replace("current_rss_observation", '''check("original_rss_observation", host["rss_observation"]["peak_observed_bytes"] == 371240960 and host["rss_observation"]["maximum_reported_VmHWM_bytes"] == 371240960)''', '''check("original_rss_observation", host["rss_observation"]["peak_observed_bytes"] == 459083776 and host["rss_observation"]["maximum_reported_VmHWM_bytes"] == 474284032)
samples = [json.loads(line, object_pairs_hook=pairs) for line in (ORIGINAL/"RSS_SAMPLES.jsonl").read_text().splitlines()]
check("53_original_rss_samples", len(samples) == host["rss_observation"]["samples"] == 53)
check("terminal_exit_branch_not_exercised", host["rss_observation"]["terminal_exit_observations"] == [])
check("observed_limits_not_exceeded", host["through_child_exit_seconds"] <= 60 and max(host["rss_observation"]["peak_observed_bytes"],host["rss_observation"]["maximum_reported_VmHWM_bytes"]) <= 2147483648 and len(raw_result) <= 134217728)
check("exact_command_and_child", load(ORIGINAL/"HOST_COMMAND.json")["command"] == lock["command"] == host["command"] and load(ORIGINAL/"HOST_CHILD_STARTED.json")["invocation_id"] == host["invocation_id"])
check("current_host_custody_identity", pin((ORIGINAL/"HOST_RECEIPT.json").read_bytes()) == {"git_blob":"4cfee02b309fcaf1538c77f476fe3ed2994ce91c","bytes":4589,"sha256":"da33ffbbf695a2b39bc8b25b14043258094962291592aa2a26ecc48c6339cbf2"})''')
replace("current_program_filename", '"reopen_third_column_to65.js", bindings["source"]', '"resume_third_column_to65.js", bindings["source"]')
replace("eleven_input_label", 'check("ten_exact_inputs",', 'check("eleven_exact_inputs",')
replace("eleven_input_authentication", '''check("host_same_ten_inputs", [{k:r[k] for k in ("argument","path","pin")} for r in bindings["inputs"]] == host_auth["inputs"])''', '''check("host_same_eleven_inputs", len(bindings["inputs"]) == 11 and [{k:r[k] for k in ("argument","path","pin")} for r in bindings["inputs"]] == host_auth["inputs"])
check("worker_same_eleven_inputs", bindings["inputs"] == input_auth["inputs"])
check("source_and_boundary_all_receipts", bindings["source"] == input_auth["program"] == query_started["program"] == host_auth["source"] and bindings["boundary"] == input_auth["boundary"] == query_started["boundary"] == host_auth["boundary"])
prior_result = data["resume0"]
check("exact_prior_snapshot_input", next(r["pin"] for r in bindings["inputs"] if r["argument"] == "resume0") == boundary["prior_result"])
check("prior_result_matches_closed_comparison", prior_result["counts"] == prior_comparison["counts"] and prior_result["stopped"] == prior_comparison["algorithm_stop"])''')
replace("load_prior_complete_states_without_equations", '''check("imported_late_count", sum(v.bit_count() for m in late.values() for v,l,w in m.values()) == 8227)

new, forced = {}, {}''', '''check("imported_late_count", sum(v.bit_count() for m in late.values() for v,l,w in m.values()) == 8227)
prior_future = {}
load_masks(prior_result["memo_extension"],prior_future,3,False)
prior_forced = {r["phase"]:dict(r["entries"]) for r in prior_result["forced_extension"]}
check("reuse1310870_prior_future_without_equations", sum(v.bit_count() for m in prior_future.values() for v,l,w in m.values()) == 1310870)
check("reuse348294_prior_forced_without_equations", sum(map(len,prior_forced.values())) == 348294)
check("prior_complete_level_shapes", sorted(prior_future) == list(range(22,66)) and sorted(prior_forced) == [22,23,24])

new, forced = {}, {}''')
replace("fresh_future_disjoint_prior", '''        check("new_future_disjoint_inherited_late", not v&a)
    check("no_unfinished_future_bits",''', '''        check("new_future_disjoint_inherited_late", not v&a)
        a,b,c = prior_future[t].get(k,(0,0,0))
        check("fresh_future_disjoint_prior_complete", not v&a)
    check("no_unfinished_future_bits",''')
replace("fresh_forced_disjoint_prior", '''        m[k] = v
    check("no_recorded_unfinished_forced_keys",''', '''        check("fresh_forced_disjoint_prior_complete", k not in prior_forced[t])
        m[k] = v
    check("no_recorded_unfinished_forced_keys",''')
replace("prior_future_lookup_before_fresh", '''for label, m in (("old_late",late.get(t,{})),("new_future",new[t])):''', '''for label, m in (("old_late",late.get(t,{})),("prior_future",prior_future[t]),("new_future",new[t])):''')
replace("prior_forced_lookup_before_fresh", '''    if k in forced[t]:
        return forced[t][k]>0,"new_forced"''', '''    if k in prior_forced[t]:
        return prior_forced[t][k]>0,"prior_forced"
    if k in forced[t]:
        return forced[t][k]>0,"new_forced"''')
replace("incremental_accounting", '''check("algorithm_stopped_at_bucket_boundary",not result["complete"] and result["stopped"]["reason"] == "memo_buckets")''', '''check("algorithm_stopped_at_bucket_boundary",not result["complete"] and result["stopped"]["reason"] == "memo_buckets")
check("exact_new_partial_status",result["status"] == "INCOMPLETE_SAVED_MEMO_NO_UNFINISHED_NEGATIVE_CLAIMS")
check("fresh_counts_exact_boundary",actual_counts["completed_future_states"] == boundary["expected"]["fresh_future"] == 147907 and actual_counts["completed_forced_states"] == boundary["expected"]["fresh_forced"] == 479149)
check("prior_counts_reused_exactly",counts["resumed_snapshot_count"] == 1 and counts["resumed_future_classifications"] == 1310870 and counts["resumed_forced_classifications"] == 348294 and counts["retained_horizon_decisions"] == 218)
check("fresh_entered_counts",counts["entered_future_states"] == 147907 and counts["entered_forced_states"] == 479150)''')
tail_start = current.index('third_input = data["thirdBase"]\n')
replace("fresh_decisions_cumulative_projection_and_report", current[tail_start:], (ROOT/"DECISION_REVIEW_TEMPLATE.py.txt").read_text())

ast.parse(current)
forward = prior
for operation in operations:
    assert forward.count(operation["before"]) == 1
    forward = forward.replace(operation["before"],operation["after"],1)
inverse = current
for operation in reversed(operations):
    assert inverse.count(operation["after"]) == 1
    inverse = inverse.replace(operation["after"],operation["before"],1)
assert forward == current and inverse == prior
old_functions = {n.name:ast.get_source_segment(prior,n) for n in ast.parse(prior).body if isinstance(n,ast.FunctionDef)}
new_functions = {n.name:ast.get_source_segment(current,n) for n in ast.parse(current).body if isinstance(n,ast.FunctionDef)}
unchanged = [name for name,text in old_functions.items() if new_functions.get(name) == text]
assert set(old_functions)-set(unchanged) == {"lookup_future","lookup_forced"}
assert all(name in unchanged for name in ["recorded_successor","source_low","load_masks"])
(ROOT/"verify_saved_resume.py").write_text(current)
record = {"schema":"p196-third65-resume-static-review-utility-inverse-v1",
          "predecessor":pin(prior),"successor":pin(current),"operations":operations,
          "whole_forward_exact":True,"whole_inverse_exact":True,"parse_only_passed":True,
          "unchanged_full_functions":unchanged,"changed_lookup_functions":["lookup_future","lookup_forced"],
          "query_invocations":0,"validator_invocations":0}
text = json.dumps(record,indent=2)+"\n"
(ROOT/"UTILITY_WHOLE_INVERSE.json").write_text(text)
print(json.dumps({"source":pin(current),"inverse":pin(text),"operation_count":len(operations),"unchanged_functions":len(unchanged),"parse_only":True}))
