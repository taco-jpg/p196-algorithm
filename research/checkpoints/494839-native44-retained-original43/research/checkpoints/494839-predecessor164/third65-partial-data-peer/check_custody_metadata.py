#!/usr/bin/env python3
"""Metadata-only supplement to the completed nonrecursive saved-data comparison."""
import hashlib,json
from pathlib import Path
R=Path(__file__).resolve().parent
O=Path("/workspace/scratch/494839441414/root_third65_reopening_execution")
S=Path("/workspace/scratch/494839441414/frontier_third65_reopening_source_review")
def pin(b):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def load(p): return json.loads(p.read_bytes())
checks=[]
def check(name,p):
 checks.append({"name":name,"pass":bool(p)})
 if not p: raise AssertionError(name)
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
 check("published raw identity "+row["path"],row["pin"]==observed[row["path"]])
 check("remote blob create retained "+row["path"],row["remote_blob_created"] is True)
 check("exact direct readback distinction "+row["path"],row["full_readback"] is (row["path"]!="RESULT_DATA.json"))
check("transport raw pin",transport["original_result"]==comparison["result"])
check("transport parts exact",index["transport_parts"]==transport["parts"] and len(transport["parts"])==6)
check("transport total encoded bytes",sum(x["pin"]["bytes"] for x in transport["parts"])==transport["base64"]["bytes"])
check("raw direct readback not claimed",transport["whole_result_direct_readback"] is False and transport["parts_complete_remote_readback"] is True)
check("transport pin matches index",pin((R/"ORIGINAL_TRANSPORT.json").read_bytes())==index["transport"])
for key in ("status","complete","stopped","counts"):
 check("summary retains raw field "+key,summary[key]==execution[key])
check("summary retains host qualification",summary["host_outcome"]==host["outcome"] and summary["host_kill_reason"]==host["kill_reason"])
check("input authentication same invocation",auth["invocation_id"]==host["invocation_id"])
check("input authentication source",auth["program"]==bindings["source"] and auth["boundary"]==bindings["boundary"])
check("input authentication complete10",auth["inputs"]==bindings["inputs"])
check("input authentication same limits",auth["limits"]==execution["stopped"]["limits"])
check("no extra middle profiles",auth["no_middle_profile_assumptions"] is True and auth["source_phase_interval"]==[22,65])
check("pre-invocation input authentication",auth["mathematical_invocations_before_this_record"]==0)
check("host attempt same invocation",attempt["invocation_id"]==host["invocation_id"])
check("same child pid",auth["process"]["pid"]==child["pid"]==child["process_group"])
check("same monitor pid",auth["process"]["ppid"]==attempt["monitor_pid"])
check("same command",command["command"]==host["command"])
check("command input isolation",command["NODE_OPTIONS_removed"] is True and command["new_session"] is True and command["stdin"]=="DEVNULL")
for key in ("status","complete","counts","surviving_parameters"):
 check("stdout exact worker field "+key,stdout[key]==execution[key])
check("stdout raw pin",stdout["result"]==comparison["result"])
check("stdout receipt pin",{k:stdout["receipt"][k] for k in ("git_blob","bytes","sha256")}==observed["EXECUTION_RECEIPT.json"])
result={"schema":"p196-third65-partial-custody-metadata-supplement-v1","status":"PASS_NO_QUERY_OR_DATA_REPLAY",
 "checks":checks,"check_count":len(checks),"original_index":pin((R/"ORIGINAL_CUSTODY_INDEX.json").read_bytes()),
 "original_transport":pin((R/"ORIGINAL_TRANSPORT.json").read_bytes()),"original_summary":pin((R/"ORIGINAL_SUMMARY.json").read_bytes()),
 "data_comparison":pin((R/"COMPARISON.json").read_bytes()),
 "raw_direct_readback":False,"raw_local_complete_hash_verified":True,
 "parent_transport_full_readback_claim_preserved":True,
 "query_invocations":0,"search_calls":0,"transport_decodes":0}
raw=(json.dumps(result,indent=2)+"\n").encode()
(R/"CUSTODY_SUPPLEMENT.json").write_bytes(raw)
print(json.dumps({"checks":len(checks),"pin":pin(raw)}))
