#!/usr/bin/env python3
"""Bind the exact Native69 activation and two controls before data publication."""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess

REPO="taco-jpg/p196-algorithm"
REPOSITORY_ID=1417407400
def pin(b):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def read(p):
 assert p.is_file() and not p.is_symlink(),str(p)
 return p.read_bytes()
def save(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists() or p.is_symlink():
  assert p.is_file() and not p.is_symlink() and p.read_bytes()==b
  return
 with p.open("xb") as f:f.write(b)
def encoded(o):
 return (json.dumps(o,indent=2,sort_keys=True)+"\n").encode()
def main():
 ap=argparse.ArgumentParser();ap.add_argument("--root",required=True);args=ap.parse_args()
 root=Path(args.root).resolve();ctl=root/"controls";work=Path(os.environ["GITHUB_WORKSPACE"]).resolve()
 assert not (root/"evidence/SAME_WORKFLOW_BOUND.json").exists()
 pub_raw=read(ctl/"PUBLICATION_CONTROL.json");pub=json.loads(pub_raw)
 expected=json.loads(os.environ["P196_PUBLICATION_CONTROL_PIN"]);assert pin(pub_raw)==expected
 c_raw=read(ctl/"CONTROL.json");c=json.loads(c_raw)
 assert pub["schema"]=="root197-native69-single-job-publication-control-v1"
 assert c["schema"]=="root197-compact-math-hosted69-control-v1"
 assert pub["repository"]==c["repository"]==REPO and pub["repository_id"]==c["repository_id"]==REPOSITORY_ID
 assert pub["branch"]==c["branch"] and pub["workflow_path"]==c["workflow_path"]
 assert pub["native_job_name"]==c["native_job_name"]=="native" and pub["publisher_job_name"]==c["publisher_job_name"]=="native"
 assert pub["native_control"]==pin(c_raw) and pub["native_reporter"]==c["files"]["report.py"]
 assert pub["queued_case_count"]==len(c["cases"])==2
 assert pub["publisher_source"]==c["files"]["publish_same_run.py"]==pin(read(ctl/"publish_same_run.py"))
 assert pub["publication_binder"]==c["files"]["bind_publication.py"]==pin(read(Path(__file__).resolve()))
 assert pub["original_budget"]==c["original_budget"]
 assert c["original_budget"]["original_seconds"]==19800 and c["original_budget"]["next_debit_seconds"]==19652 and c["original_budget"]["next_remaining_seconds"]==148
 assert pub["native_job_seconds"]==c["native_job_timeout_seconds"]==120
 assert pub["publisher_job_seconds"]==120 and pub["publisher_child_seconds"]==20 and pub["after_child_reserve_seconds"]==12
 assert pub["publication_bind_seconds"]==3 and c["native_evidence_reserve_seconds"]==35
 assert os.environ["GITHUB_REPOSITORY"]==REPO and os.environ["GITHUB_REF"]=="refs/heads/"+c["branch"]
 assert os.environ["GITHUB_EVENT_NAME"]=="push" and os.environ["GITHUB_RUN_ATTEMPT"]=="1" and os.environ["GITHUB_JOB"]=="native"
 head=os.environ["GITHUB_SHA"];run=os.environ["GITHUB_RUN_ID"]
 assert re.fullmatch(r"[0-9a-f]{40}",head) and run.isdigit() and int(run)>0
 ev=json.loads(read(Path(os.environ["GITHUB_EVENT_PATH"])))
 assert ev["created"] is False and ev["deleted"] is False and ev["forced"] is False
 def git(*argv):
  return subprocess.check_output(["git","-C",str(work),*argv],timeout=5)
 an=c["packet_path"]+"/ACTIVATION.json";activation_raw=read(work/an);act=json.loads(activation_raw)
 parent=git("rev-parse","HEAD^").decode().strip()
 assert git("rev-parse","HEAD").decode().strip()==head and parent==act["preparation_commit"]==ev["before"]
 assert act["control"]==pin(c_raw) and act["publication_control"]==expected
 wf_raw=read(work/c["workflow_path"]);assert act["workflow"]==pin(wf_raw)
 assert act["case_ids"]==[x["id"] for x in c["cases"]] and act["branch"]==c["branch"]
 assert len(c["cases"])==2 and c["cases"][0]["module"]=="CompactDonorBZeroActualWindow" and c["cases"][0]["requires_cases"]==[]
 assert c["cases"][1]["module"]=="CompactDonorLow30RightJoin" and c["cases"][1]["requires_cases"]==[]
 assert ev["head_commit"]["message"]==c["activation_message"] and git("show","-s","--format=%B","HEAD").decode().strip()==c["activation_message"]
 assert git("diff-tree","--no-commit-id","--name-only","-r","HEAD").decode().splitlines()==[an]
 commits={}
 for ref,name in [(head,"activation.commit"),(parent,"preparation.commit")]:
  raw=git("cat-file","commit",ref)
  assert hashlib.sha1(b"commit "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==ref
  if ref==parent:
   headers,message=raw.split(b"\n\n",1)
   parents=[line.split(b" ",1)[1].decode() for line in headers.splitlines() if line.startswith(b"parent ")]
   assert parents==[c["preparation_parent"]] and message.decode().strip()==c["preparation_message"]
  save(root/"evidence/preentry"/name,raw);commits[name]=pin(raw)
 save(root/"evidence/preentry/ACTIVATION.json",activation_raw)
 record={"schema":"root197-native69-single-job-bound-v1","status":"EXACT_NATIVE_AND_PUBLICATION_CONTROLS_BOUND",
  "repository":REPO,"head":head,"run_id":int(run),"run_attempt":1,"branch":c["branch"],"preparation_commit":parent,
  "publication_control":expected,"native_control":pin(c_raw),"publisher_source":pub["publisher_source"],
  "binder":pub["publication_binder"],"workflow":pin(wf_raw),"activation":pin(activation_raw),"commits":commits,
  "mathematical_execution_calls":0,"provider_executions":0,"budget_mutations":0,"ref_mutations":0}
 save(root/"evidence/SAME_WORKFLOW_BOUND.json",encoded(record))
 print(json.dumps({"status":record["status"],"run_id":int(run),"head":head}),flush=True)
if __name__=="__main__":main()
