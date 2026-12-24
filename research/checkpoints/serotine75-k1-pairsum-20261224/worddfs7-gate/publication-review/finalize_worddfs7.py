#!/usr/bin/env python3
"""Copy/release WordDFS7 only after one explicit actual root parent; no publishing or native proof work."""
from pathlib import Path
import argparse, difflib, hashlib, json, re, shutil, sys
from review_worddfs7_release import held_baseline, review_release
ROOT=Path("/workspace/scratch/075963184f49")
HELD=ROOT/"manager88_k1_worddfs7_held_gate"
DEFAULT_RELEASED=ROOT/"manager88_k1_worddfs7_released_gate"
STATUS="RELEASED_FOR_ROOT_REVIEW_NOT_PUBLISHED"
BRANCH="research/serotine75-k1-pairsum-verify-20261224"
PREFIX="research/checkpoints/serotine75-k1-pairsum-20261224/worddfs7-gate"
WORKFLOW_DEST=".github/workflows/serotine75-k1-pairsum.yml"
PLACEHOLDER="WORDDFS7_FINAL_MANIFEST_SHA256_PENDING"
TRIGGERS="'on':\n  push:\n    branches: [research/serotine75-k1-pairsum-verify-20261224]\n    paths:\n      - .github/workflows/serotine75-k1-pairsum.yml\n      - research/checkpoints/serotine75-k1-pairsum-20261224/worddfs7-gate/**\n"
def deny(event,args):
 if event in {"subprocess.Popen","os.system","os.posix_spawn","os.fork","os.forkpty","os.exec","socket.connect","socket.getaddrinfo","http.client.connect"}:raise RuntimeError("LOCAL_RELEASE_FORBIDS: "+event)
sys.addaudithook(deny);sys.dont_write_bytecode=True
def need(ok,label):
 if not ok:raise RuntimeError(label)
def digest(data):return hashlib.sha256(data).hexdigest()
def json_bytes(obj):return (json.dumps(obj,indent=2)+"\n").encode()
def template_check():
 b=held_baseline()
 report={"status":"PREPARED_AWAITING_EXPLICIT_ACTUAL_ROOT_PARENT","parent_commit":None,"released_directory_created":False,"held_packet_files":len(b["packet_members"]),"fixed_accepted_dependencies":14,"source_sha256":b["manifest"]["targets"][0]["sha256"],"audit_sha256":b["manifest"]["imported_audit"]["sha256"],"held_manifest_sha256":digest(b["manifest_bytes"]),"held_workflow_sha256":digest(b["workflow_bytes"]),"original_independent_review_checks":205,"original_independent_review_sha256":b["independent_sha256"],"original_root_review_sha256":b["root_review_sha256"],"old_dependency_proofs_repeated":0,"native_processes_started":0,"network_calls":0,"remote_mutations":0}
 path=Path(__file__).resolve().parent/"TEMPLATE_CHECK.json";path.write_bytes(json_bytes(report))
 print(json.dumps(report,indent=2));return report
def release(parent,out):
 need(re.fullmatch("[0-9a-f]{40}",parent) is not None,"Provide exactly one actual lowercase40-hex parent supplied by root")
 need(out.is_absolute() and out.is_relative_to(ROOT),"Released directory must be inside the authorized workspace")
 need(not out.is_relative_to(HELD),"Held packet must remain unchanged")
 need(not out.exists(),"Released directory already exists; preserve it")
 b=held_baseline();old=b["manifest"];raw=b["manifest_bytes"].decode()
 changes={"ready":True,"status":STATUS,"parent_commit":parent}
 for key,value in changes.items():
  anchor="  "+json.dumps(key)+": "+json.dumps(old[key])+",\n"
  replacement="  "+json.dumps(key)+": "+json.dumps(value)+",\n"
  need(raw.count(anchor)==1,"Unique held manifest field required: "+key)
  raw=raw.replace(anchor,replacement,1)
 c=json.loads(raw);need(c=={**old,**changes},"Only ready/status/parent may change")
 manifest=raw.encode();mh=digest(manifest)
 workflow=b["workflow_bytes"].decode()
 need(workflow.count("'on': {}\n")==1,"Unique empty held trigger required")
 workflow=workflow.replace("'on': {}\n",TRIGGERS,1)
 oldguard="    if: false # HELD until root final parent and manifest release\n"
 need(workflow.count(oldguard)==1,"Unique held job guard required")
 workflow=workflow.replace(oldguard,"    if: github.run_attempt == 1\n",1)
 need(workflow.count(PLACEHOLDER)==2,"Exactly two original manifest placeholders required")
 workflow=workflow.replace(PLACEHOLDER,mh)
 out.mkdir(parents=True,exist_ok=False)
 for name in b["packet_members"]:
  source=HELD/"packet"/name;dest=out/"packet"/name
  dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(source,dest)
 (out/"packet/manifest.json").write_bytes(manifest)
 (out/"workflow.yml.txt").write_text(workflow)
 pub=dict(b["publication"])
 pub.update({"status":"RELEASE_LOCAL_COPY_NOT_PUBLISHED","expected_final_parent":parent,"workflow_is_disabled_skeleton":False,"manifest_sha256":mh,"files":[],"root_review_required_before_activation":True,"new_ref_or_workflow_activation":False})
 for name in b["packet_members"]:
  data=(out/"packet"/name).read_bytes()
  pub["files"].append({"local":"packet/"+name,"destination":PREFIX+"/"+name,"bytes":len(data),"sha256":digest(data)})
 data=(out/"workflow.yml.txt").read_bytes()
 pub["files"].append({"local":"workflow.yml.txt","destination":WORKFLOW_DEST,"bytes":len(data),"sha256":digest(data)})
 (out/"PUBLICATION_MAP.json").write_bytes(json_bytes(pub))
 inputs={"status":"ROOT_PARENT_ARGUMENT_BOUND_LOCAL_ONLY","parent_commit":parent,"parent_provenance":"EXPLICIT_ROOT_INPUT_NO_REMOTE_LOOKUP_PERFORMED","held_manifest_sha256":digest(b["manifest_bytes"]),"held_workflow_sha256":digest(b["workflow_bytes"]),"held_root_review_sha256":b["root_review_sha256"],"held_independent205_review_sha256":b["independent_sha256"],"unchanged_source_sha256":old["targets"][0]["sha256"],"unchanged_audit_sha256":old["imported_audit"]["sha256"],"accepted_dependency_count":14,"allowed_manifest_changes":changes,"no_mathematical_acceptance_claim":True}
 (out/"RELEASE_INPUTS.json").write_bytes(json_bytes(inputs))
 for filename,before,after in [("manifest.release.diff",b["manifest_bytes"].decode(),raw),("workflow.release.diff",b["workflow_bytes"].decode(),workflow)]:
  diff="".join(difflib.unified_diff(before.splitlines(keepends=True),after.splitlines(keepends=True),fromfile="held/"+filename.removesuffix(".release.diff"),tofile="released/"+filename.removesuffix(".release.diff")))
  (out/filename).write_text(diff)
 report=review_release(out,parent)
 (out/"RELEASE_DELTA_REVIEW.json").write_bytes(json_bytes(report))
 for name in b["packet_members"]:
  expected=b["manifest_bytes"] if name=="manifest.json" else (out/"packet"/name).read_bytes()
  need((HELD/"packet"/name).read_bytes()==expected,"Held input changed during release: "+name)
 need((HELD/"workflow.skeleton.yml.txt").read_bytes()==b["workflow_bytes"],"Held workflow changed during release")
 receipt={"status":"LOCAL_RELEASE_READY_FOR_ROOT_INDEPENDENT_REVIEW_NOT_PUBLISHED","released_directory":str(out),"parent_commit":parent,"manifest_sha256":mh,"workflow_sha256":digest(data),"publication_map_sha256":digest((out/"PUBLICATION_MAP.json").read_bytes()),"delta_review_sha256":digest((out/"RELEASE_DELTA_REVIEW.json").read_bytes()),"metadata_check_count":report["check_count"],"unchanged_packet_files":29,"total_packet_files":30,"publication_files_including_workflow":31,"held_sources_unchanged":True,"original205_review_inherited_by_exact_bytes_outside_release_fields":True,"old_dependency_proofs_repeated":0,"native_processes_started":0,"network_calls":0,"remote_mutations":0,"new_mathematical_acceptance":False,"root_review_required_before_activation":True}
 (out/"RELEASE_RECEIPT.json").write_bytes(json_bytes(receipt))
 print(json.dumps(receipt,indent=2));return receipt
def main():
 ap=argparse.ArgumentParser(description=__doc__)
 mode=ap.add_mutually_exclusive_group(required=True);mode.add_argument("--check-template",action="store_true");mode.add_argument("--parent")
 ap.add_argument("--released-dir",type=Path,default=DEFAULT_RELEASED)
 a=ap.parse_args()
 if a.check_template:template_check()
 else:release(a.parent,a.released_dir)
if __name__=="__main__":main()
