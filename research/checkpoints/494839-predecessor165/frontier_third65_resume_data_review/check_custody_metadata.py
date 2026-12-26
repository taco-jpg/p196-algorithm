#!/usr/bin/env python3
"""Metadata-only custody supplement; no query, graph traversal or decoding."""
import hashlib
import json
from pathlib import Path

R=Path(__file__).resolve().parent
B=R.parent
O=B/"root_third65_resume_execution"
S=B/"frontier_third65_resume_source_review"
def pin(raw):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            "bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}
def pairs(items):
    out={}
    for k,v in items:
        if k in out:raise AssertionError("duplicate JSON field "+k)
        out[k]=v
    return out
def load(path):return json.loads(path.read_bytes(),object_pairs_hook=pairs)
checks=[]
def check(name,passed):
    checks.append({"name":name,"pass":bool(passed)})
    if not passed:raise AssertionError(name)
def emit(name,value):
    raw=(json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode()
    (R/name).write_bytes(raw)
    return pin(raw)

comparison=load(R/"COMPARISON.json")
index=load(R/"ORIGINAL_CUSTODY_INDEX.json")
transport=load(R/"ORIGINAL_TRANSPORT.json")
summary=load(R/"ORIGINAL_SUMMARY.json")
bindings=load(S/"INPUT_BINDINGS.json")
host=load(O/"HOST_RECEIPT.json")
execution=load(O/"EXECUTION_RECEIPT.json")
auth=load(O/"INPUT_AUTHENTICATION.json")
attempt=load(O/"HOST_ATTEMPT_STARTED.json")
child=load(O/"HOST_CHILD_STARTED.json")
command=load(O/"HOST_COMMAND.json")
stdout=load(O/"STDOUT.txt")
observed={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in comparison["original_files"]}
check("exact13 published custody paths",len(index["files"])==13 and {x["path"] for x in index["files"]}==set(observed))
for row in index["files"]:
    check("published identity "+row["path"],{k:row[k] for k in ("git_blob","bytes","sha256")}==observed[row["path"]])
    check("direct readback distinction "+row["path"],row["direct_full_readback"] is (row["path"]!="RESULT_DATA.json"))
    check("lossless transport distinction "+row["path"],row["all_bytes_readback_via_lossless_transport"] is (row["path"]=="RESULT_DATA.json"))
check("all original files unchanged",index["original_files_unchanged"] is True)
check("exact source review and control",index["source"]==bindings["source"]["git_blob"] and index["source_peer"]==comparison["source_peer"] and index["driver_peer"]==comparison["control_peer"]["git_blob"])
check("one invocation despite publication reset",index["original_mathematical_invocations"]==1 and index["runtime_reset_during_publication"] is True and index["recovery_repeated_mathematical_invocation"] is False)
check("transport raw pin",transport["raw"]==comparison["result"])
check("transport18 bounded parts",len(transport["parts"])==18 and transport["part_size"]==100000 and len({r["path"] for r in transport["parts"]})==18)
for n,row in enumerate(transport["parts"],1):
    check("transport exact part "+str(n),row["path"]==f"RESULT_DATA.part{n:03d}.b64.txt" and row["bytes"]==(100000 if n<18 else 16548) and len(row["git_blob"])==40 and len(row["sha256"])==64)
check("transport encoded size",sum(x["bytes"] for x in transport["parts"])==transport["base64"]["bytes"]==1716548)
check("raw direct whole readback not claimed",transport["direct_whole_raw_readback"] is False and transport["raw_direct_whole_readback"] is False)
check("parent complete transport readback retained",transport["raw_git_blob_created"] is True and transport["all_original_bytes_remotely_available_and_readback_via_lossless_transport"] is True and transport["remote_part_full_readbacks"]==18 and transport["original_small_file_full_readbacks"]==12)
check("transport all12 small originals exact",transport["original_small_files"]=={k:v for k,v in observed.items() if k!="RESULT_DATA.json"})
check("index transport whole pin",pin((R/"ORIGINAL_TRANSPORT.json").read_bytes())=={k:index["transport"][k] for k in ("git_blob","bytes","sha256")})
check("summary index exact",summary["original_index"]==pin((R/"ORIGINAL_CUSTODY_INDEX.json").read_bytes()))
check("summary transport exact",summary["transport"]==pin((R/"ORIGINAL_TRANSPORT.json").read_bytes()))
check("summary raw result exact",summary["result"]==comparison["result"])
check("summary complete counts exact",summary["counts"]==execution["counts"]==comparison["counts"])
check("summary partial qualification",summary["status"]=="COMPUTATIONAL_PARTIAL_NOT_LEAN_VERIFIED" and summary["host_outcome"]==host["outcome"]=="PARTIAL_COMPLETED_MEMO_RETAINED")
check("summary exact cursor",summary["cursor"]==execution["stopped"]["active_decision"] and summary["stop_reason"]==execution["stopped"]["reason"]=="memo_buckets")
check("summary prior host failure retained",summary["previous_host_qualification_unchanged"]=="d925 raw-result-retained/RSS_UNOBSERVABLE; not relabelled or replayed.")
fresh=comparison["fresh_negative_decision_coverage"]
check("fresh149 negative74 positive",sum(not x["feasible"] for x in fresh)==summary["new_negative_decisions"]==149 and sum(x["feasible"] for x in fresh)==summary["new_positive_decisions"]==74)
check("summary exact new exclusion list",summary["new_excluded_parameters"]==execution["new_excluded_parameters"])
result_data=load(O/"RESULT_DATA.json")
positive_decisions=[d for d in result_data["future_decisions"] if d["feasible"]]
check("summary161 positive decisions",len(positive_decisions)==summary["completed_positive_decisions"]==161)
check("summary63 positive root families",len({tuple(d["parameter"]) for d in positive_decisions})==summary["positive_parameter_families"]==63)
check("summary cumulative52 list",summary["cumulative_excluded_parameters"]==[[p[k] for k in ("V","K","x","y")] for p in result_data["cumulative_excluded_parameters"]])
check("summary original elapsed fields",summary["call_elapsed_ms"]==execution["elapsed_call_ms"] and summary["host_wall_seconds"]==host["host_wall_seconds"] and summary["peak_observed_rss_bytes"]==host["rss_observation"]["peak_observed_bytes"])
check("input same invocation",auth["invocation_id"]==host["invocation_id"])
check("input complete11/source/boundary",auth["inputs"]==bindings["inputs"] and auth["program"]==bindings["source"] and auth["boundary"]==bindings["boundary"])
check("input same algorithm limits",auth["limits"]==execution["stopped"]["limits"])
check("no extra middle profiles",auth["no_middle_profile_assumptions"] is True and auth["source_phase_interval"]==[22,65])
check("input authentication before query",auth["mathematical_invocations_before_this_record"]==0)
check("attempt same invocation",attempt["invocation_id"]==host["invocation_id"])
check("same owned child pid",auth["process"]["pid"]==child["pid"]==child["process_group"])
check("same monitor pid",auth["process"]["ppid"]==attempt["monitor_pid"])
check("same isolated command",command["command"]==host["command"] and command["NODE_OPTIONS_removed"] is True and command["new_session"] is True and command["stdin"]=="DEVNULL")
for key in ("status","complete","counts","surviving_parameters"):
    check("stdout original worker field "+key,stdout[key]==execution[key])
check("stdout raw pin",stdout["result"]==comparison["result"])
check("stdout receipt pin",{k:stdout["receipt"][k] for k in ("git_blob","bytes","sha256")}==observed["EXECUTION_RECEIPT.json"])
samples=[json.loads(line,object_pairs_hook=pairs) for line in (O/"RSS_SAMPLES.jsonl").read_text().splitlines()]
check("exact sample count",len(samples)==53==host["rss_observation"]["samples"])
check("sample maximum RSS",max(r["rss_bytes"] for r in samples)==host["rss_observation"]["peak_observed_bytes"])
check("sample maximum high water",max(r["hwm_bytes"] for r in samples)==host["rss_observation"]["maximum_reported_VmHWM_bytes"])
check("samples same owned pid",all(r["pid"]==child["pid"] for r in samples))
check("samples monotone time",all(a["elapsed_seconds"]<=b["elapsed_seconds"] for a,b in zip(samples,samples[1:])))
check("terminal fallback branch not exercised",host["rss_observation"]["terminal_exit_observations"]==[])

result={"schema":"p196-third65-resume-custody-metadata-supplement-v1","status":"PASS_NO_QUERY_OR_STATE_EQUATION_REPLAY",
 "check_count":len(checks),"checks":checks,
 "original_index":pin((R/"ORIGINAL_CUSTODY_INDEX.json").read_bytes()),
 "original_transport":pin((R/"ORIGINAL_TRANSPORT.json").read_bytes()),
 "original_summary":pin((R/"ORIGINAL_SUMMARY.json").read_bytes()),
 "data_comparison":pin((R/"COMPARISON.json").read_bytes()),
 "raw_direct_readback":False,"raw_local_complete_hash_verified":True,
 "parent_transport_full_readback_claim_preserved":True,
 "independent_transport_part_fetches":0,"transport_decodes":0,
 "review_accounting_clarification":{"prior_complete_successor_equations_repeated":0,
   "meaning":"No inherited classification successor-obligation loops were repeated. Fresh positive witness paths were checked end to end and may refer to inherited states.",
   "fresh_positive_witness_paths":74,"fresh_witness_edge_identity_checks":74*43},
 "query_invocations":0,"search_calls":0,"native_invocations":0}
result_pin=emit("CUSTODY_SUPPLEMENT.json",result)
print(json.dumps({"checks":len(checks),"pin":result_pin}))
