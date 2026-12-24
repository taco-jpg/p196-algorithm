#!/usr/bin/env python3
"""Freeze the four-source/five-endpoint packet without native execution."""
import ast,hashlib,importlib.util,json,sys
from pathlib import Path
sys.dont_write_bytecode=True
def ident(b):return {"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def save(p,v):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,sort_keys=True,indent=2)+"\n")
root=Path(__file__).resolve().parent;cp=root.parent;packet=root/"packet"
spec=importlib.util.spec_from_file_location("original_parser",packet/"helpers/lean_source.py");policy=importlib.util.module_from_spec(spec);spec.loader.exec_module(policy)
roster=[
 ("OriginalNongrowthNineRuns",11340,"7364d69e06dcebc687549f880a4fbcd891040bed6d519b8040a1efac89dc2501",["original_nongrowth_nine_run_iff"]),
 ("Original0110Grammar",8301,"b08501688ca700732de08e12f4204073178200eeffd51ec8d7bd973a165160de",["nongrowth_then_original110_iff_original0110"]),
 ("Original0110Canonical",3673,"221d732d5b513532eae35d86e99e52a29542e741dfd1d213135a7854cfd6cec1",["canonical_nongrowth_two_overflows_fourth_palindrome_iff_original","actual196_nongrowth_two_overflows_fourth_palindrome_iff_original"]),
 ("Original0110ModularControl",1978,"a068b0e04ebe903acf055950f46eb31b49f5ce7ed2652698da3c02981140dd92",["original0110_modular_first_hit_control"])]
targets=[]
for basename,size,sha,eps in roster:
 raw=(cp/"draft"/(basename+".lean.txt")).read_bytes();pin=ident(raw);assert pin["bytes"]==size and pin["sha256"]==sha
 name="sources/P196/Direct196Nongrowth/"+basename+".lean";path=packet/name;path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(raw)
 targets.append({"module":"P196.Direct196Nongrowth."+basename,"source_path":name,**pin,
  "imports":policy.imports(raw.decode()),"endpoints":["Direct196Nongrowth."+ep for ep in eps],
  "verification_status":"UNVERIFIED_NEW_SOURCE_PENDING_NATIVE_GATE"})
audit=(cp/"draft/Original0110Expanded.audit.lean.txt").read_bytes()
assert ident(audit)["sha256"]=="b9bff92a80c66d3a8cc61e1ef1bd661552ad12751acd2e769023442f9ae0dacf" and len(audit)==3757
(packet/"ImportedExpandedAudit.lean").write_bytes(audit)
for name in ["Original0110ExpandedAuditReview.json","Original0110SourceReview.json","OriginalNongrowthNineRuns.proof-notes.json"]:
 path=packet/"source_reviews"/name;path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes((cp/"draft"/name).read_bytes())
legacy=json.loads((root/"originals/n152_input/control.json").read_text())
for f in packet.rglob("*.py"):ast.parse(f.read_text())
files={p.relative_to(packet).as_posix():ident(p.read_bytes()) for p in sorted(packet.rglob("*")) if p.is_file() and p.name!="control.json"}
control={"schema":"p196-original0110-frozen-standalone-gate-v1",
 "status":"FROZEN_PREPARATION_REQUIRES_ROOT_REVIEW_NO_NATIVE_YET",
 "source_checkpoint_commit":"9d7e6bfadf9ee6de1144b777e96a6972d484ba0c",
 "required_source_ancestor":"9d7e6bfadf9ee6de1144b777e96a6972d484ba0c",
 "source_first_preserved_commit":"794e2a0062e3ce99db11398b3540ecf14f16cb80",
 "new_module_count":4,"new_endpoint_count":5,"original_module_count":78,"targets":targets,
 "audit":{"path":"ImportedExpandedAudit.lean",**ident(audit),"endpoints":[ep for t in targets for ep in t["endpoints"]],
  "statement_review":"Five fully expanded intended types, not merely declaration-name/axiom checks"},
 "toolchain":legacy["toolchain"],"checker_commit":legacy["checker_commit"],"runtime":legacy["runtime"],
 "runtime_hydration":{"original_artifact_id":17786433755,"original_run":51633588102,
   "artifact_sha256":"5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8",
   "bundle_sha256":"0afe2758510887ad4ed57fbe0e38e7be76732d550f2a0fc3e4ec44f650d87f80",
   "hydrator_sha256":"801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867",
   "qualification":"Original runtime export passed; unrelated original catalogue failure is not relabelled as pass."},
 "original_archives":json.loads((root/"original_archives.json").read_text()),
 "old_compilations_allowed":False,"old_replays_allowed":False,"publish_to_main":False,
 "canonical_verifier_or_policy_changes":False,"planned_native_processes":9,
 "limits":{"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpu_affinity_count":1,"LEAN_NUM_THREADS":1},
 "root_review":{"approved":False,"status":"Pending final frozen packet review. No native launch authorized by this preparation."},
 "packet_files":files}
save(packet/"control.json",control)
save(root/"packet_inventory.json",{"status":"PREPARED_NO_NATIVE","control":ident((packet/"control.json").read_bytes()),
 "packet_files":files,"new_module_count":4,"new_endpoint_count":5,"original_module_count":78})
print(json.dumps({"status":"FROZEN_PREPARATION_NO_NATIVE","control":ident((packet/"control.json").read_bytes()),"packet_members":len(files)+1}))
