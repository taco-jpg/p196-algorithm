#!/usr/bin/env python3
"""Narrow metadata-only comparison of WordDFS7 release bytes against the reviewed held packet."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, json, re, stat, sys
ROOT=Path("/workspace/scratch/075963184f49")
HELD=ROOT/"manager88_k1_worddfs7_held_gate"
INDEPENDENT=ROOT/"manager88-k1-window-retention/WORDDFS7_INDEPENDENT_HELD_CONTROL_REVIEW.json"
MANIFEST_SHA="a42c595db03c13a5d265180190e6e8c391777b9a9d8e10aa4bd6aec098e8212d"
WORKFLOW_SHA="2383068eb0ed157ebe628f9061e2e82dce6f31097d07da5446d6ad69c4036bf7"
PUBLICATION_SHA="6b3e3cbe63708af22be3ccff5d80d496390e3aaa01d2467bd9632d4386fa9369"
ROOT_REVIEW_SHA="191987401b1ee84217e7f062f2ed66dab19f36d00d072de5146de1f2f432814c"
INDEPENDENT_SHA="c910690450ea759a94d4ea053758bfafb83c2946968dbfd7e56745bc7a8e654d"
BRANCH="research/serotine75-k1-pairsum-verify-20261224"
PREFIX="research/checkpoints/serotine75-k1-pairsum-20261224/worddfs7-gate"
WORKFLOW_DEST=".github/workflows/serotine75-k1-pairsum.yml"
RELEASE_STATUS="RELEASED_FOR_ROOT_REVIEW_NOT_PUBLISHED"
PLACEHOLDER="WORDDFS7_FINAL_MANIFEST_SHA256_PENDING"
PUSH_BLOCK="'on':\n  push:\n    branches: [research/serotine75-k1-pairsum-verify-20261224]\n    paths:\n      - .github/workflows/serotine75-k1-pairsum.yml\n      - research/checkpoints/serotine75-k1-pairsum-20261224/worddfs7-gate/**\n"
HELD_GUARD="    if: false # HELD until root final parent and manifest release\n"
RELEASE_GUARD="    if: github.run_attempt == 1\n"
def deny(event,args):
 if event in {"subprocess.Popen","os.system","os.posix_spawn","os.fork","os.forkpty","os.exec","socket.connect","socket.getaddrinfo","http.client.connect"}:
  raise RuntimeError("METADATA_ONLY_FORBIDS: "+event)
sys.addaudithook(deny)
sys.dont_write_bytecode=True
def need(ok,label):
 if not ok:raise RuntimeError(label)
def digest(data):return hashlib.sha256(data).hexdigest()
def read(path):
 a=path.lstat();need(stat.S_ISREG(a.st_mode) and a.st_nlink==1,"Regular non-hardlinked file required: "+str(path))
 data=path.read_bytes();b=path.lstat()
 need((a.st_ino,a.st_size,a.st_mtime_ns)==(b.st_ino,b.st_size,b.st_mtime_ns),"Input changed: "+str(path))
 return data
def safe(name):
 p=PurePosixPath(name)
 need(name and not p.is_absolute() and ".." not in p.parts and "\\" not in name and p.as_posix()==name,"Unsafe relative member")
 return name
def held_baseline():
 raw=read(HELD/"packet/manifest.json");need(digest(raw)==MANIFEST_SHA,"Held manifest changed")
 workflow=read(HELD/"workflow.skeleton.yml.txt");need(digest(workflow)==WORKFLOW_SHA,"Held workflow changed")
 pubraw=read(HELD/"PUBLICATION_MAP.json");need(digest(pubraw)==PUBLICATION_SHA,"Held publication map changed")
 rootraw=read(HELD/"ROOT_HELD_CONTROL_REVIEW.json");need(digest(rootraw)==ROOT_REVIEW_SHA,"Root held review changed")
 indepraw=read(INDEPENDENT);need(digest(indepraw)==INDEPENDENT_SHA,"Independent held review changed")
 c=json.loads(raw);pub=json.loads(pubraw);indep=json.loads(indepraw)
 need(c["ready"] is False and c["parent_commit"]=="ROOT_FINAL_PARENT_PENDING" and c["status"]=="HELD_WAITING_ROOT_FINAL_PARENT_AFTER_LOADED11","Held release fields differ")
 need(indep["status"]=="PASS_HELD_CONTROL_REVIEW_NOT_EXECUTION_AUTHORIZATION" and indep["check_count"]==205 and indep["blocking_control_findings"]==[],"Original205 scope differs")
 expected={"manifest.json",*c["controls"],*c["frozen_inputs"]}
 actual={p.relative_to(HELD/"packet").as_posix() for p in (HELD/"packet").rglob("*") if p.is_file()}
 need(expected==actual and len(actual)==30,"Held exact thirty-file packet differs")
 for name,want in {**c["controls"],**c["frozen_inputs"]}.items():need(digest(read(HELD/"packet"/safe(name)))==want,"Held frozen member differs: "+name)
 need({x["local"] for x in pub["files"]}=={"packet/"+n for n in actual},"Held publication inventory differs")
 need(len(pub["files"])==30 and pub["branch"]==BRANCH and pub["workflow_destination"]==WORKFLOW_DEST,"Held publication scope differs")
 need(len(c["project_dependencies"])==14 and len(c["accepted_word40_pairs"])==13,"Fourteen accepted dependencies required")
 need(c["targets"][0]["sha256"]=="4b97b119374ede53748eb05b99678f60236ac9ac52b45d06da61f59f2541edc3" and c["imported_audit"]["sha256"]=="948faca6564b9dd5da3f8420c8b3e3f715fba28249cf1603ee1af11fdd758c3c","Frozen source/audit differs")
 return {"manifest":c,"manifest_bytes":raw,"workflow_bytes":workflow,"publication":pub,"packet_members":sorted(actual),"independent_sha256":digest(indepraw),"root_review_sha256":digest(rootraw)}
def review_release(released,parent):
 need(re.fullmatch("[0-9a-f]{40}",parent) is not None,"One explicit lowercase40-hex root parent required")
 baseline=held_baseline();old=baseline["manifest"];checks=[]
 def ck(label,ok):need(ok,label);checks.append(label)
 raw=read(released/"packet/manifest.json");new=json.loads(raw);mh=digest(raw)
 ck("manifest keys unchanged",set(new)==set(old))
 changed={k for k in old if old[k]!=new[k]}
 ck("exactly three manifest fields changed",changed=={"ready","status","parent_commit"})
 ck("root-supplied parent exact",new["parent_commit"]==parent)
 ck("ready true and released review status",new["ready"] is True and new["status"]==RELEASE_STATUS)
 restored=raw.decode()
 for key in ["ready","status","parent_commit"]:
  before="  "+json.dumps(key)+": "+json.dumps(new[key])+",\n"
  after="  "+json.dumps(key)+": "+json.dumps(old[key])+",\n"
  ck("one release line "+key,restored.count(before)==1)
  restored=restored.replace(before,after,1)
 ck("inverse manifest delta recovers every original byte",restored.encode()==baseline["manifest_bytes"])
 actual={p.relative_to(released/"packet").as_posix() for p in (released/"packet").rglob("*") if p.is_file()}
 ck("exact same thirty packet members",actual==set(baseline["packet_members"]))
 unchanged=[]
 for name in baseline["packet_members"]:
  if name=="manifest.json":continue
  a=read(HELD/"packet"/name);b=read(released/"packet"/name)
  ck("unchanged packet "+name,a==b);unchanged.append({"path":"packet/"+name,"bytes":len(b),"sha256":digest(b)})
 workflow=read(released/"workflow.yml.txt");text=workflow.decode()
 ck("exact same75 push branch and two paths",text.count(PUSH_BLOCK)==1)
 ck("no second trigger block",len(re.findall(r"(?m)^'?on'?:",text))==1)
 ck("one attempt1 job guard",text.count(RELEASE_GUARD)==1 and HELD_GUARD not in text)
 ck("two final manifest pins",text.count(mh)==2 and PLACEHOLDER not in text)
 inverse=text.replace(PUSH_BLOCK,"'on': {}\n",1).replace(RELEASE_GUARD,HELD_GUARD,1).replace(mh,PLACEHOLDER)
 ck("inverse workflow delta recovers every original byte",inverse.encode()==baseline["workflow_bytes"])
 ck("runtime provider and accepted source-object context unchanged",all(new[k]==old[k] for k in ["runtime","archives","project_dependencies","accepted_word40_pairs","accepted_word40","dfs16"]))
 ck("strict controls resources and native plan unchanged",all(new[k]==old[k] for k in ["controls","frozen_inputs","native_flags","policy","whole_wall_seconds","planned_native_stages","dependency_compilations","dependency_replays"]))
 ck("seven full contracts and source exact",new["targets"]==old["targets"] and new["endpoints"]==old["endpoints"] and new["imported_audit"]==old["imported_audit"])
 pub=json.loads(read(released/"PUBLICATION_MAP.json"))
 ck("publication parent and manifest exact",pub["expected_final_parent"]==parent and pub["manifest_sha256"]==mh)
 ck("same sole branch and workflow destination",pub["branch"]==BRANCH and pub["workflow_destination"]==WORKFLOW_DEST)
 ck("local unreleased-to-remote publication state",pub["status"]=="RELEASE_LOCAL_COPY_NOT_PUBLISHED" and pub["new_ref_or_workflow_activation"] is False)
 ck("workflow explicitly included",pub["workflow_is_disabled_skeleton"] is False and len(pub["files"])==31)
 expected={("packet/"+n,PREFIX+"/"+n) for n in baseline["packet_members"]}|{("workflow.yml.txt",WORKFLOW_DEST)}
 ck("complete exact31 publication mapping",{(x["local"],x["destination"]) for x in pub["files"]}==expected and len({x["destination"] for x in pub["files"]})==31)
 for item in pub["files"]:
  blob=read(released/safe(item["local"]))
  ck("publication bytes "+item["local"],len(blob)==item["bytes"] and digest(blob)==item["sha256"])
 ck("original composition carrier path retained",pub["original_carrier_path_retained"]==baseline["publication"]["original_carrier_path_retained"])
 ck("no old controllers changed",pub["existing_Loaded11_Word40_controllers_modified"] is False)
 return {"status":"PASS_NARROW_RELEASE_DELTA_METADATA_ONLY_ROOT_REVIEW_REQUIRED","parent_commit":parent,"parent_provenance":"EXPLICIT_ROOT_INPUT_NO_REMOTE_LOOKUP_PERFORMED","check_count":len(checks),"checks":checks,"manifest_sha256":mh,"workflow_sha256":digest(workflow),"publication_map_sha256":digest(read(released/"PUBLICATION_MAP.json")),"allowed_manifest_fields":["ready","status","parent_commit"],"allowed_workflow_changes":["same75 push branch/path triggers","attempt1 job guard","two final manifest SHA256 substitutions"],"unchanged_packet_files":unchanged,"unchanged_packet_file_count":29,"publication_files":31,"accepted_dependency_count":14,"original_held_independent_checks":205,"original_held_independent_review_sha256":baseline["independent_sha256"],"original_root_review_sha256":baseline["root_review_sha256"],"old_dependency_proofs_repeated":0,"native_processes_started":0,"network_calls":0,"remote_mutations":0,"new_mathematical_acceptance":False,"root_review_required_before_activation":True}
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--parent",required=True);ap.add_argument("--released-dir",required=True,type=Path);args=ap.parse_args()
 report=review_release(args.released_dir,args.parent)
 path=args.released_dir/"NARROW_DELTA_READBACK.json";path.write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps({k:v for k,v in report.items() if k not in {"checks","unchanged_packet_files"}},indent=2))
if __name__=="__main__":main()
