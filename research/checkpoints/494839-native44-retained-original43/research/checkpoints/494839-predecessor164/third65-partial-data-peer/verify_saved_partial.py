#!/usr/bin/env python3
"""Read-only check of completed saved masks and their algebraic successor obligations.
No queried program, recursive feasibility function, source module, or native tool is invoked.
"""
import collections
import hashlib
import json
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BASE = Path("/workspace/scratch/494839441414")
ORIGINAL = BASE / "root_third65_reopening_execution"
PREPARATION = BASE / "root_third65_reopening_preparation"
REVIEW = BASE / "frontier_third65_reopening_source_review"
MASK = (1 << 19) - 1
checks = collections.Counter()
statistics = collections.Counter()
started = time.monotonic()

def pin(raw):
    if isinstance(raw, str):
        raw = raw.encode()
    return {"git_blob": hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
def pairs(items):
    out = {}
    for key, value in items:
        if key in out:
            raise AssertionError("duplicate JSON field "+key)
        out[key] = value
    return out
def load(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=pairs)
def check(category, condition, detail=None):
    checks[category] += 1
    if not condition:
        raise AssertionError(json.dumps({"category":category,"detail":detail}))
def emit(name, value):
    text = json.dumps(value, ensure_ascii=False, indent=2)+"\n"
    (ROOT/name).write_text(text)
    return pin(text)
def pkey(parameter):
    return tuple(parameter[k] for k in ("V","K","x","y"))
def bit_values(mask):
    while mask:
        one = mask & -mask
        yield one.bit_length()-1
        mask -= one

boundary = load(ROOT/"BOUNDARY.json")
raw_result = (ORIGINAL/"RESULT_DATA.json").read_bytes()
check("raw_result_identity", pin(raw_result) == boundary["result"])
result = json.loads(raw_result, object_pairs_hook=pairs)
host = load(ORIGINAL/"HOST_RECEIPT.json")
execution = load(ORIGINAL/"EXECUTION_RECEIPT.json")
lock = load(ORIGINAL/"INVOCATION_LOCK.json")
query_started = load(ORIGINAL/"QUERY_STARTED.json")
host_auth = load(ORIGINAL/"HOST_AUTHENTICATION.json")
input_auth = load(ORIGINAL/"INPUT_AUTHENTICATION.json")
bindings = load(REVIEW/"INPUT_BINDINGS.json")
check("prior_source_peer_input_bindings", pin((REVIEW/"INPUT_BINDINGS.json").read_bytes()) == boundary["input_bindings"])
original_files = []
for row in host["artifacts"]:
    raw = (ORIGINAL/row["path"]).read_bytes()
    expected = {k:row[k] for k in ("git_blob","bytes","sha256")}
    check("all_original_custody_bytes", pin(raw) == expected, row["path"])
    original_files.append({"path":row["path"],**expected})
check("twelve_host_bound_files", len(original_files) == 12 and len({r["path"] for r in original_files}) == 12)
original_files.append({"path":"HOST_RECEIPT.json",**pin((ORIGINAL/"HOST_RECEIPT.json").read_bytes())})
check("host_failure_qualification_unchanged", host["outcome"] == "RAW_RESULT_RETAINED_PROCESS_OR_HOST_FAILURE" and host["kill_reason"] == "RSS_UNOBSERVABLE")
check("worker_zero_exit_raw_verified", host["exit_code"] == 0 and host["original_result_raw_verified"] is True and host["verification_error"] is None)
check("one_original_invocation", host["mathematical_invocations"] == 1 and host["retry_allowed"] is False and execution["new_mathematical_invocations"] == 1)
for row in (execution,lock,query_started,host_auth):
    if "invocation_id" in row:
        check("same_invocation_identity", row["invocation_id"] == host["invocation_id"])
check("exact_started_receipt", execution["started"] == query_started)
check("exact_execution_result_pin", {k:execution["original_result"][k] for k in ("git_blob","bytes","sha256")} == boundary["result"])
for key in ("status","complete","stopped","counts"):
    check("worker_receipt_matches_raw_result", execution[key] == result[key], key)
check("original_rss_observation", host["rss_observation"]["peak_observed_bytes"] == 371240960 and host["rss_observation"]["maximum_reported_VmHWM_bytes"] == 371240960)
check("original_limits", host["limits"] == {"wall_seconds":60,"node_old_space_mib":1536,"rss_bytes":2147483648,"result_bytes":134217728})
for filename, expected in (("reopen_third_column_to65.js", bindings["source"]), ("BOUNDARY.json", bindings["boundary"])):
    check("exact_reviewed_source_and_boundary", pin((PREPARATION/filename).read_bytes()) == expected, filename)
check("original_source_review_bound", query_started["source_review"] == boundary["source_peer"])
data = {}
for item in bindings["inputs"]:
    raw = Path(item["path"]).read_bytes()
    check("ten_exact_inputs", pin(raw) == item["pin"], item["argument"])
    value = json.loads(raw, object_pairs_hook=pairs)
    data[item["argument"]] = value[item["json_field"]] if item["json_field"] else value
check("host_same_ten_inputs", [{k:r[k] for k in ("argument","path","pin")} for r in bindings["inputs"]] == host_auth["inputs"])
flat, left = data["flat"], data["leftRows"]
stages = {s["phase"]:s for s in flat if 22 <= s["phase"] <= 65}
out = {t:{} for t in range(22,65)}
for t in range(23,66):
    for i,c,j in stages[t]["edges"]:
        check("saved_deterministic_edges", (i,c) not in out[t-1])
        out[t-1][i,c] = j
one = {}
for level in data["firstBase"]["levels"]:
    one[level["phase"]] = [list(level["visited"]),list(level["live"])]
for level in data["firstDelta"]["memo_extension"]:
    v,l = one[level["phase"]]
    for i,(a,b) in enumerate(zip(level["visited_added"],level["live_added"])):
        check("inherited_one_disjoint_delta", not v[i]&a and not b&~a)
        v[i] |= a
        l[i] |= b
def load_masks(levels, into, arity, extension):
    for level in levels:
        phase = level["phase"]
        target = into.setdefault(phase,{})
        for row in level["entries"]:
            if arity == 2:
                i,x,v,l,w = row
                key = i*19+x
            else:
                i,x,y,v,l,w = row
                key = (i*19+x)*19+y
            old = target.get(key,(0,0,0))
            check("inherited_mask_subsets", 0 <= v <= MASK and not l&~v and not w&~l)
            check("inherited_mask_disjoint_delta", not old[0]&v if extension else key not in target)
            target[key] = (old[0]|v,old[1]|l,old[2]|w)
two, third = {}, {}
load_masks(data["twoBase"]["levels"],two,2,False)
load_masks(data["twoDelta"]["memo_extension"],two,2,True)
load_masks(data["thirdBase"]["levels"],third,3,False)
load_masks(data["thirdDelta"]["memo_extension"],third,3,True)
old_forced_two = {r["phase"]:dict(r["entries"]) for r in data["twoBase"]["forced_levels"]}
old_forced_three = {r["phase"]:dict(r["entries"]) for r in data["thirdBase"]["forced_levels"]}
late = {}
for level in data["lateBase"]["levels"]:
    m = late.setdefault(level["phase"],{})
    for i,x,y,z,v,eta,child in level["entries"]:
        k = (i*19+x)*19+y
        a,b,c = m.get(k,(0,0,0))
        bit = 1<<z
        check("unchanged_late_unique_key", not a&bit)
        m[k] = (a|bit,b|(bit if v else 0),c|(bit if v and eta == 1 else 0))
check("imported_one_count", sum(v.bit_count() for vs,_ in one.values() for v in vs) == 124289)
check("imported_two_count", sum(v.bit_count() for m in two.values() for v,l,w in m.values()) == 38020)
check("imported_three_count", sum(v.bit_count() for m in third.values() for v,l,w in m.values()) == 75390)
check("imported_third_dead_count", sum((v&~l).bit_count() for m in third.values() for v,l,w in m.values()) == 67893)
check("imported_late_count", sum(v.bit_count() for m in late.values() for v,l,w in m.values()) == 8227)

new, forced = {}, {}
phase_counts = []
for level in result["memo_extension"]:
    t = level["phase"]
    check("new_phase_identity", t not in new and 22 <= t <= 65)
    m = new.setdefault(t,{})
    count = live = 0
    for i,x,y,v,l,w in level["entries"]:
        k = (i*19+x)*19+y
        check("new_future_key_and_masks", 0 <= i < len(stages[t]["states"]) and 0 <= x < 19 and 0 <= y < 19 and k not in m and 0 < v <= MASK and not l&~v and not w&~l, (t,i,x,y))
        m[k] = (v,l,w)
        count += v.bit_count()
        live += l.bit_count()
        if t <= 53:
            ov,ol = one[t]
            check("new_future_not_lower_one_dead", not ((ov[i] & (1<<x)) and not (ol[i] & (1<<x))))
            tv,tl,tw = two[t].get(i*19+x,(0,0,0))
            check("new_future_not_lower_two_dead", not ((tv & (1<<y)) and not (tl & (1<<y))))
            a,b,c = third[t].get(k,(0,0,0))
            check("new_future_not_inherited_third_dead", not v&(a&~b))
        a,b,c = late.get(t,{}).get(k,(0,0,0))
        check("new_future_disjoint_inherited_late", not v&a)
    check("no_unfinished_future_bits", level["unfinished_keys"] == [])
    phase_counts.append({"phase":t,"buckets":len(m),"completed":count,"positive":live,"negative":count-live})
check("all44_future_levels", sorted(new) == list(range(22,66)))
forced_counts = []
for level in result["forced_extension"]:
    t = level["phase"]
    check("new_forced_phase", t in (22,23,24) and t not in forced)
    m = forced.setdefault(t,{})
    for k,v in level["entries"]:
        check("new_forced_key_and_value", isinstance(k,int) and 0 <= k < len(stages[t]["states"])*6859*8 and k%8 < (1<<(25-t)) and v in (0,1,2) and k not in m)
        m[k] = v
    check("no_recorded_unfinished_forced_keys", level["unfinished_keys"] == [])
    forced_counts.append({"phase":t,"keys":len(m),"positive":sum(v>0 for v in m.values()),"negative":sum(v==0 for v in m.values())})
check("all3_forced_levels", sorted(forced) == [22,23,24])

def inherited_dead(t,i,x,y,z):
    if t > 53:
        return None
    v,l = one[t]
    if v[i]&(1<<x) and not l[i]&(1<<x):
        return "old_one_negative"
    a,b,c = two[t].get(i*19+x,(0,0,0))
    if a&(1<<y) and not b&(1<<y):
        return "old_two_negative"
    a,b,c = third[t].get((i*19+x)*19+y,(0,0,0))
    if a&(1<<z) and not b&(1<<z):
        return "old_third_negative"
    return None
def lookup_future(t,i,x,y,z):
    reason = inherited_dead(t,i,x,y,z)
    if reason:
        return False,reason
    k,bit = (i*19+x)*19+y,1<<z
    for label, m in (("old_late",late.get(t,{})),("new_future",new[t])):
        a,b,c = m.get(k,(0,0,0))
        if a&bit:
            return bool(b&bit),label
    return None,"unrecorded"
def lookup_forced(t,i,x,y,z,code):
    if t == 25:
        return lookup_future(t,i,x,y,z)
    reason = inherited_dead(t,i,x,y,z)
    if reason:
        return False,reason
    pair = ((i*19+x)*19+y)*8+code
    k = (((i*19+x)*19+y)*19+z)*8+code
    if old_forced_two[t].get(pair) == 0:
        return False,"old_forced_two_negative"
    if old_forced_three[t].get(k) == 0:
        return False,"old_forced_three_negative"
    if k in forced[t]:
        return forced[t][k]>0,"new_forced"
    return None,"unrecorded"

low_cache = {}
def source_low(t,i):
    k = (t,i)
    if k not in low_cache:
        r = left[t%8]
        c = 0
        for a in r+r+r[:((t+3)//4)%20]+stages[t]["states"][i]:
            c = (a+c)//10
        check("recorded_prefix_low_bit", c in (0,1))
        low_cache[k] = c
    return low_cache[k]
def recorded_successor(t,i,x,y,z,eta):
    L = source_low(t,i)
    h2 = (z+eta)//10
    h1 = (y+h2)//10
    h0 = (x+h1)//10
    L1 = (x+L)//10
    L2 = (y+L1)//10
    if t%2:
        high = ((x+h1)%10,(y+h2)%10,(z+eta)%10)
    else:
        high = ((stages[t]["states"][i][-1]+h0)%10,(x+h1)%10,(y+h2)%10)
    q = ((x+L)%10+high[0],(y+L1)%10+high[1],(z+L2)%10+high[2])
    j = out[t].get((i,h0))
    statistics["recorded_scalar_successor_checks"] += 1
    return j,q,h0

# This is a flat check of already exported conclusions, never a feasibility recursion.
for t,m in new.items():
    for k,(visited,positive,choice) in m.items():
        i,rem = divmod(k,361)
        x,y = divmod(rem,19)
        for z in bit_values(visited):
            live = bool(positive&(1<<z))
            if t == 65:
                check("free_terminal_export_is_positive",live)
                continue
            choices = [(1 if choice&(1<<z) else 0)] if live else [0,1]
            for eta in choices:
                j,q,h0 = recorded_successor(t,i,x,y,z,eta)
                if j is None:
                    check("recorded_positive_has_saved_edge",not live,(t,i,x,y,z,eta))
                    statistics["checked_missing_base_edges"] += 1
                    continue
                value,origin = lookup_future(t+1,j,*q)
                check("completed_future_successor_obligation",value is live,(t,i,x,y,z,eta,j,q,value,origin))
                statistics["future_child_"+origin] += 1
for t,m in forced.items():
    for key,v in m.items():
        xyz,code = divmod(key,8)
        i,rem = divmod(xyz,6859)
        x,rem = divmod(rem,361)
        y,z = divmod(rem,19)
        check("new_forced_not_inherited_negative", inherited_dead(t,i,x,y,z) is None)
        pair = ((i*19+x)*19+y)*8+code
        check("new_forced_not_inherited_two_or_three_negative",old_forced_two[t].get(pair) != 0 and old_forced_three[t].get(key) != 0)
        for eta in ([v-1] if v else [0,1]):
            j,q,h0 = recorded_successor(t,i,x,y,z,eta)
            if h0 != code%2 or j is None:
                check("recorded_forced_positive_carry_and_edge",v == 0,(t,key,v,eta))
                statistics["checked_forced_rejections"] += 1
                continue
            value,origin = lookup_forced(t+1,j,*q,code//2)
            check("completed_forced_successor_obligation",value is (v>0),(t,key,v,eta,value,origin))
            statistics["forced_child_"+origin] += 1

counts = result["counts"]
actual_counts = {
    "completed_future_states":sum(r["completed"] for r in phase_counts),
    "completed_future_live":sum(r["positive"] for r in phase_counts),
    "completed_future_dead":sum(r["negative"] for r in phase_counts),
    "completed_forced_states":sum(r["keys"] for r in forced_counts),
    "completed_forced_live":sum(r["positive"] for r in forced_counts),
    "completed_forced_dead":sum(r["negative"] for r in forced_counts)}
for key,value in actual_counts.items():
    check("completed_state_accounting",counts[key] == value,key)
check("exact500000_reserved_buckets",sum(len(m) for m in new.values())+sum(len(m) for m in forced.values()) == counts["reserved_memo_buckets"] == 500000)
check("single_unrecorded_interrupted_entry",counts["entered_future_states"]+counts["entered_forced_states"]-actual_counts["completed_future_states"]-actual_counts["completed_forced_states"] == counts["unfinished_entered_states"] == 1)
check("no_exported_pending_bits",counts["pending_future_bits"] == 0)
check("algorithm_stopped_at_bucket_boundary",not result["complete"] and result["stopped"]["reason"] == "memo_buckets")

third_input = data["thirdBase"]
old_decisions = {(d["preimage"],d["future"]):d for d in third_input["future_decisions"]}
new_decisions = {(d["preimage"],d["future"]):d for d in result["future_decisions"]}
check("unique218_decisions",len(new_decisions) == len(result["future_decisions"]) == 218)
contexts = {c["id"]:c for c in third_input["incoming_contexts"]}
preimages = {p["preimage"]:p for p in third_input["incoming_preimages"]}
projection = {(d["preimage"],d["future"]):d for d in data["projection"]["decisions"]}
coverage = []
reopened_order = []
for d in result["future_decisions"]:
    key = (d["preimage"],d["future"])
    old = old_decisions[key]
    for field in ("parameter","old_index","c21","carries"):
        check("same_decision_history",d[field] == old[field],(key,field))
    if d.get("reused_old_negative"):
        expected = dict(old,reused_old_negative=True)
        check("complete_old_negative_identity",d == expected and old["feasible"] is False)
        continue
    if d.get("reused_extending_chosen_witness"):
        p = projection[key]
        expected = dict(old,reused_extending_chosen_witness=True,terminal53=p["terminal53"],
                        witness_reference={"projection_decision":p["ordinal"],"late_root":p["terminal53"]})
        check("complete_retained_positive_identity",d == expected and p["status"] == "CHOSEN_WITNESS_EXTENDS_TO65")
        continue
    check("only_failed_chosen_decisions_reopened",d.get("reopened_after_failed_chosen_witness") is True and old["feasible"] is True and projection[key]["status"] == "CHOSEN_WITNESS_FAILS_PARENT_UNRESOLVED")
    reopened_order.append(key)
    p = preimages[d["preimage"]]
    context = contexts[p["context"]]
    code = sum(c << n for n,c in enumerate(d["carries"]))
    witness = d["witness"]
    if witness is None:
        check("negative_decision_flag",d["feasible"] is False)
        last = len(p["candidate_indices"])
    else:
        check("positive_decision_flag",d["feasible"] is True)
        chosen = witness["incoming_context_index"]
        check("same_incoming_context",witness["incoming_context"] == p["context"] and chosen in p["candidate_indices"])
        q = context["triples"][chosen]
        for field,value in q.items():
            check("same_saved_incoming_values",witness[field] == value,(key,field))
        last = p["candidate_indices"].index(chosen)
    reasons = collections.Counter()
    digest = hashlib.sha256()
    for n in p["candidate_indices"][:last]:
        q = context["triples"][n]
        value,reason = lookup_forced(22,p["old_index"],q["x22"],q["y22"],q["z22"],code)
        check("every_completed_negative_candidate",value is False,(key,n,reason))
        reasons[reason] += 1
        digest.update(json.dumps([n,q["x22"],q["y22"],q["z22"],code,reason],separators=(",",":")).encode()+b"\n")
    coverage.append({"preimage":key[0],"future":key[1],"parameter":d["parameter"],"feasible":d["feasible"],
                     "candidate_count":len(p["candidate_indices"]),"completed_negative_candidates":last,
                     "negative_origins":dict(reasons),"ordered_negative_lookup_sha256":digest.hexdigest()})
    if witness is not None:
        path = witness["path22_to65"]
        check("complete44_phase_positive_path",len(path) == 44 and [q["phase"] for q in path] == list(range(22,66)))
        check("positive_initial_same_values",path[0]["state"] == [p["old_index"],witness["x22"],witness["y22"],witness["z22"]])
        remaining = code
        for position,point in enumerate(path):
            t = point["phase"]
            i,x,y,z = point["state"]
            value,origin = lookup_forced(t,i,x,y,z,remaining) if t<25 else lookup_future(t,i,x,y,z)
            check("recorded_witness_positive_classification",value is True,(key,t,origin))
            if t == 65:
                check("terminal_witness_eta_null",point["eta"] is None)
                continue
            eta = point["eta"]
            check("witness_carry_bit",eta in (0,1))
            j,q,h0 = recorded_successor(t,i,x,y,z,eta)
            check("recorded_positive_successor_identity",path[position+1]["state"] == [j,*q],(key,t))
            if t<25:
                check("same_forced_carry_history",h0 == remaining%2)
                remaining //= 2

active = result["stopped"]["active_decision"]
active_key = (active["preimage"],active["future"])
check("active_decision_not_exported",active_key not in new_decisions and old_decisions[active_key]["feasible"] is True)
p = preimages[active["preimage"]]
context = contexts[p["context"]]
code = sum(c<<n for n,c in enumerate(old_decisions[active_key]["carries"]))
check("965_completed_active_candidates",active["candidate_position"] == active["completed_candidates"] == 965)
for n in p["candidate_indices"][:965]:
    q = context["triples"][n]
    value,reason = lookup_forced(22,p["old_index"],q["x22"],q["y22"],q["z22"],code)
    check("active_prefix_only_completed_negative",value is False,(n,reason))
n = p["candidate_indices"][965]
q = context["triples"][n]
value,reason = lookup_forced(22,p["old_index"],q["x22"],q["y22"],q["z22"],code)
check("interrupted_candidate_unrecorded",n == active["last_candidate_index"] and value is None,reason)
unresolved = [k for k,d in old_decisions.items() if d["feasible"] and k not in new_decisions]
check("331_unresolved_not_negative",len(unresolved) == counts["unresolved_old_positive_decisions"] == 331)
ordered_reopened = [(d["preimage"],d["future"]) for d in third_input["future_decisions"] if d["feasible"] and projection[(d["preimage"],d["future"])]["status"] != "CHOSEN_WITNESS_EXTENDS_TO65"]
check("completed_prefix_before_stop",set(reopened_order) == set(ordered_reopened[:195]) and active_key == ordered_reopened[195])
expected_records,dropped = [],[]
for old in third_input["records"]:
    retained = []
    for w in old["retained_future"]:
        d = new_decisions.get((old["preimage"],w))
        if d is not None and d["feasible"] is False:
            dropped.append({"phase16_record":old["phase16_record"],"preimage":old["preimage"],"future":w})
        else:
            retained.append(w)
    if retained:
        expected_records.append(dict(old,before_phase65_extension=old["retained_future"][:],retained_future=retained))
check("472_exact_retained_records",result["records"] == expected_records and len(expected_records) == 472)
check("388_exact_dropped_choices",result["dropped_future_choices"] == dropped and len(dropped) == 388)
livekeys = {tuple(preimages[r["preimage"]]["parameter"]) for r in expected_records}
surviving = [p for p in third_input["surviving_parameters"] if pkey(p) in livekeys]
excluded = [p for p in third_input["surviving_parameters"] if pkey(p) not in livekeys]
check("111_exact_surviving_roots",result["surviving_parameters"] == surviving and len(surviving) == 111)
check("25_exact_completed_exclusions",result["new_excluded_parameters"] == excluded and len(excluded) == 25)
claim_coverage = []
for root in excluded:
    label = pkey(root)
    records = [r for r in third_input["records"] if tuple(preimages[r["preimage"]]["parameter"]) == label]
    keys = sorted({(r["preimage"],w) for r in records for w in r["retained_future"]})
    check("excluded_root_all_original_decisions_complete_negative",all(k in new_decisions and new_decisions[k]["feasible"] is False for k in keys),label)
    claim_coverage.append({"parameter":list(label),"phase16_records":[r["phase16_record"] for r in records],
                           "preimages":sorted({r["preimage"] for r in records}),"complete_negative_decision_keys":[list(k) for k in keys]})
check("execution_root_projection_unchanged",execution["new_excluded_parameters"] == [list(pkey(p)) for p in excluded] and execution["surviving_parameters"] == [list(pkey(p)) for p in surviving])
for field in ("old_one_column_query_replays","old_two_column_query_replays","old_third_column_query_replays","old_sparse_query_replays","old_terminal_query_replays","incoming_image_enumerations","old_transition_model_invocations","old_census_replays","Lean_invocations"):
    check("original_no_replay_fields",result[field] == 0,field)

summary = {"schema":"p196-third65-partial-independent-saved-data-comparison-v1",
 "status":"SAVED_DATA_CHECKS_PASS_ORIGINAL_HOST_FAILURE_QUALIFICATION_PRESERVED",
 "result":boundary["result"],"source_peer":boundary["source_peer"],
 "check_count":sum(checks.values()),"checks_by_category":dict(checks),"comparison_statistics":dict(statistics),
 "original_files":original_files,"input_bindings":bindings,"phase_counts":phase_counts,"forced_counts":forced_counts,
 "counts":counts,"complete":False,"algorithm_stop":result["stopped"],
 "host_outcome":host["outcome"],"host_kill_reason":host["kill_reason"],"worker_exit_code":host["exit_code"],
 "host_peak_observed_bytes":host["rss_observation"]["peak_observed_bytes"],
 "review_elapsed_seconds":time.monotonic()-started,
 "negative_decision_coverage":coverage,"complete25_root_coverage":claim_coverage,
 "unresolved_decisions":[list(k) for k in unresolved],
 "review_actions":{"query_invocations":0,"source_function_invocations":0,"recursive_search_calls":0,
                  "new_feasibility_states":0,"incoming_enumerations":0,"native_invocations":0,
                  "original_acquisitions":0,"single_pass_existing_state_equation_check":True},
 "qualification":"25 completed computational exclusions under the exact original width15 incoming contexts; no Lean proof or whole-cap conclusion. All331 unresolved decisions retain old alternatives. Existing completed-state obligations checked by nonrecursive read-only lookups; the reviewed query was not invoked. Original host did not PASS."}
result_pin = emit("COMPARISON.json",summary)
print(json.dumps({"status":summary["status"],"checks":summary["check_count"],
                  "statistics":dict(statistics),"comparison":result_pin,
                  "elapsed_seconds":summary["review_elapsed_seconds"]}))
