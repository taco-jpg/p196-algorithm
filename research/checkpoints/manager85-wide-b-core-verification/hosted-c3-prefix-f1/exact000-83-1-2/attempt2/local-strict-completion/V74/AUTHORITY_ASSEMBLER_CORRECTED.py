#!/usr/bin/env python3
"""DATA-only assembly using frozen authority constructors. No events, native calls or invented records."""
import sys
sys.dont_write_bytecode=True
import argparse,ast,copy,hashlib,importlib.util,os,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
AUTHORITY_SHA="0a86c1d6a8e2f27eb00786b0f47ab9c4fe0d6615e81b8f81143f4caa012dc911"
TEMPLATE_SHA="c119244b55f1951a440c96a72051d9b5e5832898f61c78781c91b2b8e586db10"
CONTROLLER_SHA="1fe4478d00e63a7a65c92390a31643351ff16e4c953678b7b1e384b3ce39f765"
REQUEST_SCHEMA="exact000-audit-only-original-record-assembly-request-v1"
PREPARE_ROLES=("selection_event","allocation_record","allocation_event","claim","host_admission","guard_result")
PREGRANT_ROLES=("claim","current_scope","priority_order","fresh_census","serialized_handoff","independent_review")
ATTEMPT="exact000audit_local257_20261226_1502"
RECORD_ROOT="/workspace/scratch/efe76f9f3d86/exact000_strict_audit_completion/authority_local1502"
OUTPUT_ROOT="/workspace/scratch/efe76f9f3d86/exact000_strict_audit_completion/completion_local1502"
path=HERE/"audit_only_authority.py";authority_raw=path.read_bytes()
if path.is_symlink() or hashlib.sha256(authority_raw).hexdigest()!=AUTHORITY_SHA:raise ValueError("Frozen authority source")
spec=importlib.util.spec_from_file_location("assembly_frozen_authority",path)
A=importlib.util.module_from_spec(spec);spec.loader.exec_module(A)
D=A.D
def require(ok,label):
 if not ok:raise ValueError(label)
def original(descriptor):
 require(isinstance(descriptor,dict) and set(descriptor)=={"path","bytes","sha256","git_blob"},
         "ACTUAL_ORIGINAL_DESCRIPTOR_REQUIRED")
 path=D.no_link_parents(Path(descriptor["path"]))
 require(type(descriptor["bytes"]) is int and 0<=descriptor["bytes"]<=8*D.MIB,"Finite original JSON record")
 raw=D.regular(path,8*D.MIB)
 require(D.pin(raw)=={k:descriptor[k] for k in ("bytes","sha256","git_blob")},"Complete supplied original identity")
 return raw,D.loads(raw)
def frozen_prefix(marker):
 # These are exact statement prefixes of the pinned pure authority validator.
 # No fixture or replacement grant is supplied. The full validator is used at seal.
 fn=next(n for n in ast.parse(authority_raw).body if isinstance(n,ast.FunctionDef) and n.name=="authorize")
 indexes=[i for i,n in enumerate(fn.body) if isinstance(n,ast.Assign)
          and any(isinstance(t,ast.Name) and t.id==marker for t in n.targets)]
 require(bool(indexes),"Frozen authority prefix boundary")
 end=indexes[0]
 if marker=="claim":
  value=fn.body[end].value
  require(isinstance(value,ast.Subscript) and isinstance(value.value,ast.Name) and value.value.id=="records"
          and isinstance(value.slice,ast.Constant) and value.slice.value=="claim","Exact source-allocation boundary")
 if marker=="binding":require(isinstance(fn.body[end].value,ast.Call) and
   isinstance(fn.body[end].value.func,ast.Name) and fn.body[end].value.func.id=="final_binding","Exact pre-grant boundary")
 derived=copy.deepcopy(fn);derived.name="checked_prefix_"+marker
 derived.body=copy.deepcopy(fn.body[:end])+[ast.Return(value=ast.Name(id="now",ctx=ast.Load()))]
 namespace=dict(A.__dict__)
 exec(compile(ast.fix_missing_locations(ast.Module(body=[derived],type_ignores=[])),
              "frozen-authority-prefix:"+AUTHORITY_SHA,"exec"),namespace)
 return namespace[derived.name]
SOURCE_PREFIX=frozen_prefix("claim")
PREGRANT_PREFIX=frozen_prefix("binding")
def actual_inputs(request,roles):
 require(isinstance(request.get("records"),dict) and set(request["records"])==set(roles),
         "Exact supplied original record roles")
 raw={};values={}
 for role in roles:raw[role],values[role]=original(request["records"][role])
 return raw,values
def claim_row(value):
 if "structuredContent" in value:value=value["structuredContent"]
 require(isinstance(value,dict) and isinstance(value.get("task"),dict),"Complete original task response")
 t=value["task"]
 require(t["agentNumber"]==257 and type(t["fence"]) is int and t["fence"]==2 and
         t["status"]=="active" and isinstance(t["taskId"],str) and t["taskId"] and
         type(t["expiresAt"]) is int and t["expiresAt"]>(time.time()+15)*1000,"Actual fresh257 fence2 claim")
 return t
def emit(root,name,value):
 raw=D.canonical(value);D.write_fresh(root/name,raw);return {"path":str(root/name),**D.pin(raw)}
def prepare(request):
 raw,v=actual_inputs(request,PREPARE_ROLES);t=claim_row(v["claim"]);p=D.plan()
 template_raw=D.regular(HERE/"UNBOUND_AUTHORIZATION.json",2*D.MIB)
 require(D.sha(template_raw)==TEMPLATE_SHA,"Exact frozen inactive template")
 require(D.sha(D.regular(HERE/"audit_only_executor.py",128*D.MIB))==CONTROLLER_SHA,"Frozen final executor")
 b=D.loads(template_raw)
 require(request.get("attempt_id")==ATTEMPT and request.get("record_root")==RECORD_ROOT
         and request.get("native_output")==OUTPUT_ROOT and request.get("allocation_reply_to")==9547,
         "Root-selected fresh local path and attempt tuple")
 allocation=A.event(v["allocation_event"],82);selection=A.event(v["selection_event"],82)
 require(allocation["seq"]==9553 and allocation.get("replyTo")==9547 and selection["seq"]==9525,
         "Actual source9553 and selection9525 originals")
 host,guard=v["host_admission"],v["guard_result"]
 require(host["schema"]=="exact000-audit-only-host-admission-v1" and
   host["status"]=="EXACT83_SAME_OBJECT_RUNTIME_DATA_READY" and host["controller"]["sha256"]==CONTROLLER_SHA
   and host["fixed_plan_sha256"]==D.PLAN_SHA and host["scope_sha256"]==p["scope_sha256"]
   and host["native_calls"]==0 and host["acceptance"] is None and
   guard["schema"]=="exact000-audit-only-executed-data-guards-v1" and guard["status"]=="PASS_ACTUAL_DATA_ONLY"
   and guard["failed_checks"]==0 and guard["native_methods_called"]==[]
   and guard["host_admission_sha256"]==D.sha(D.canonical(host)),"Exact actual amended DATA admission and guard")
 b.update(restore_root=host["restore_root"],runtime_parent=host["runtime_parent"],record_root=RECORD_ROOT,
          output_root=OUTPUT_ROOT,attempt_id=ATTEMPT,allocation_reply_to=9547,source_selection_event=9525,
          actual_local_attempt={"attempt_id":ATTEMPT,"host_identity":host["actual_executor"]})
 b["execution_authority"]={"native_task_id":t["taskId"],"native_fence":2,"executor_agent_number":257,
  "native_owner_agent_number":257,"native_allocation_event":9553,"current_scope_event":None,"priority_order_event":None}
 for role in ("selection_event","allocation_record","allocation_event","claim"):b["records"][role]=D.pin(raw[role])
 SOURCE_PREFIX(b,p,host,guard,v)
 D.no_link_parents(Path(OUTPUT_ROOT));require(not Path(OUTPUT_ROOT).exists(),"Fresh native output remains uncreated")
 root=D.fresh_directory(RECORD_ROOT)
 for role in ("selection_event","allocation_record","allocation_event"):D.write_fresh(root/(role+".json"),raw[role])
 for role in ("claim","host_admission","guard_result"):D.write_fresh(root/("preparation-"+role+".original.json"),raw[role])
 prior=A.history(p);live=A.live_binding(b,p,host,prior,selection);handoff=A.handoff_binding(b,prior)
 require(len(live)==17 and len(handoff)==15,"Frozen17 and15 projections")
 state={"schema":"exact000-audit-only-prepared-assembly-state-v1","base_binding":b,
  "authority_sha256":AUTHORITY_SHA,"controller_sha256":CONTROLLER_SHA,"fixed_plan_sha256":D.PLAN_SHA,
  "host_admission":D.pin(raw["host_admission"]),"guard_result":D.pin(raw["guard_result"]),
  "source_records":{r:D.pin(raw[r]) for r in ("selection_event","allocation_record","allocation_event")},
  "native_executed":False}
 outputs={"state":emit(root,"STATE.json",state),"base_binding":emit(root,"BASE_BINDING.json",b),
  "inactive_manifest":emit(root,"INACTIVE_MANIFEST.json",A.inactive_binding(b)),
  "live17":emit(root,"LIVE17.json",live),"handoff15":emit(root,"HANDOFF15.json",handoff)}
 return {"schema":"exact000-audit-only-assembly-result-v1","status":"INACTIVE_MANIFEST_AND_CONSTRUCTORS_PREPARED",
   "outputs":outputs,"live17_sha256":D.sha(D.canonical(live)),"native_calls":0,"posted_events":0,"activation_enabled":False}
def state_input(request):
 _,s=original(request["state"])
 require(s["schema"]=="exact000-audit-only-prepared-assembly-state-v1" and
   s["authority_sha256"]==AUTHORITY_SHA and s["controller_sha256"]==CONTROLLER_SHA and
   s["fixed_plan_sha256"]==D.PLAN_SHA and s["native_executed"] is False,"Exact prepared source state")
 b=copy.deepcopy(s["base_binding"]);root=D.no_link_parents(Path(b["record_root"]),include_leaf=True)
 require(str(root)==RECORD_ROOT and b["attempt_id"]==ATTEMPT and b["output_root"]==OUTPUT_ROOT,"Unchanged root-selected identity")
 host=A.checked_json(root/"preparation-host_admission.original.json",s["host_admission"])
 guard=A.checked_json(root/"preparation-guard_result.original.json",s["guard_result"])
 values={r:A.checked_json(root/(r+".json"),d) for r,d in s["source_records"].items()}
 return b,root,host,guard,values
def grant_body(request):
 b,root,host,guard,values=state_input(request);p=D.plan()
 raw,live=actual_inputs(request,PREGRANT_ROLES);values.update(live);t=claim_row(live["claim"])
 require(t["taskId"]==b["execution_authority"]["native_task_id"],"Same actual native task")
 for role in PREGRANT_ROLES:b["records"][role]=D.pin(raw[role])
 for role in ("current_scope","priority_order"):b["execution_authority"][role+"_event"]=A.event(values[role],257)["seq"]
 PREGRANT_PREFIX(b,p,host,guard,values)
 final=A.final_binding(b,p,host);require(len(final)==33,"Frozen33 final projection")
 for role in PREGRANT_ROLES:D.write_fresh(root/(role+".json"),raw[role])
 pre={"schema":"exact000-audit-only-pregrant-state-v1","binding":b,"final_binding":final,
      "final_binding_sha256":D.sha(D.canonical(final)),"native_executed":False}
 return {"schema":"exact000-audit-only-assembly-result-v1","status":"EXACT33_BODY_READY_NO_GRANT_INVENTED",
   "pregrant":emit(root,"PREGRANT_STATE.json",pre),"final33":emit(root,"FINAL33.json",final),
   "final33_sha256":pre["final_binding_sha256"],"native_calls":0,"posted_events":0,"activation_enabled":False}
def seal(request):
 _,root,host,guard,_=state_input(request);_,pre=original(request["pregrant"])
 require(pre["schema"]=="exact000-audit-only-pregrant-state-v1" and pre["native_executed"] is False,"Actual pregrant source state")
 b=copy.deepcopy(pre["binding"]);p=D.plan()
 grant_raw,grant=original(request["grant"]);b["records"]["final_grant"]=D.pin(grant_raw)
 b["activation_enabled"]=True
 records={r:A.checked_json(root/(r+".json"),b["records"][r]) for r in A.RECORD_ROLES if r!="final_grant"}
 records["final_grant"]=grant
 authorization=A.authorize(b,p,host,guard,records)
 require(A.final_binding(b,p,host)==pre["final_binding"] and authorization["final_binding_sha256"]==pre["final_binding_sha256"],
         "Exact granted33 body unchanged")
 require(time.time()<=authorization["latest_start_unix_seconds"],"Fresh15-second start reserve remains mandatory")
 D.write_fresh(root/"final_grant.json",grant_raw)
 return {"schema":"exact000-audit-only-assembly-result-v1","status":"ACTUAL_AUTHORIZATION_SEALED_NOT_EXECUTED",
  "authorization":emit(root,"AUTHORIZATION.json",b),
  "authority_validation":emit(root,"ASSEMBLY_AUTHORITY_VALIDATION.json",authorization),
  "latest_start_unix_seconds":authorization["latest_start_unix_seconds"],"native_calls":0,"posted_events":0,
  "native_entry_must_repeat_full_inputs_runtime_and_authority_checks":True}
def main():
 p=argparse.ArgumentParser();p.add_argument("--request",required=True);p.add_argument("--expected-request",required=True)
 a=p.parse_args();D.data_limits();raw=D.regular(Path(a.request),2*D.MIB)
 require(D.sha(raw)==a.expected_request,"Exact caller request digest")
 request=D.loads(raw);require(request["schema"]==REQUEST_SCHEMA and request["phase"] in ("prepare","grant-body","seal"),"Exact assembly phase")
 result={"prepare":prepare,"grant-body":grant_body,"seal":seal}[request["phase"]](request)
 sys.stdout.buffer.write(D.canonical(result))
if __name__=="__main__":main()
