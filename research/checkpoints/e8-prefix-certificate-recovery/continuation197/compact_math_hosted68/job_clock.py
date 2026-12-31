#!/usr/bin/env python3
"""Bind the current native job's API start time; no proof execution."""
from pathlib import Path
import argparse, datetime, hashlib, json, math, os, re, ssl, time
import urllib.request

REPO="taco-jpg/p196-algorithm"
REPOSITORY_ID=1417407400
API="https://api.github.com/repos/"+REPO+"/"
def pin(b):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def save_new(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open("xb") as f:f.write(b)
def encoded(o):
 return (json.dumps(o,indent=2,sort_keys=True)+"\n").encode()
class NoRedirect(urllib.request.HTTPRedirectHandler):
 def redirect_request(self,req,fp,code,msg,headers,newurl):
  return None
def main():
 ap=argparse.ArgumentParser();ap.add_argument("--root",required=True);args=ap.parse_args()
 root=Path(args.root).resolve();control_bytes=(root/"controls/CONTROL.json").read_bytes();c=json.loads(control_bytes)
 assert c["schema"]=="root197-compact-math-hosted68-control-v1" and c["repository"]==REPO and c["repository_id"]==REPOSITORY_ID
 assert pin(Path(__file__).read_bytes())==c["files"]["job_clock.py"]
 assert c["native_job_name"]=="native" and c["publisher_job_name"]=="publish"
 assert c["native_job_timeout_seconds"]==180 and c["native_stage_cutoff_seconds"]==169
 assert c["native_evidence_reserve_seconds"]==11 and c["native_job_clock_margin_seconds"]==1
 assert os.environ["GITHUB_REPOSITORY"]==REPO and os.environ["GITHUB_RUN_ATTEMPT"]=="1" and os.environ["GITHUB_JOB"]=="native"
 assert os.environ["GITHUB_REF"]=="refs/heads/"+c["branch"]
 head=os.environ["GITHUB_SHA"];run=os.environ["GITHUB_RUN_ID"]
 assert re.fullmatch(r"[0-9a-f]{40}",head) and run.isdigit() and int(run)>0
 bound=json.loads((root/"evidence/preentry/ACTIVATION_BOUND.json").read_bytes())
 assert bound["status"]=="EXACT_ACTIVATION_BOUND_NO_NATIVE_ENTRY" and bound["head"]==head and bound["run_id"]==int(run) and bound["run_attempt"]==1 and bound["control"]==pin(control_bytes)
 token=os.environ["P196_CLOCK_TOKEN"];assert token and "\r" not in token and "\n" not in token
 opener=urllib.request.build_opener(urllib.request.ProxyHandler({}),NoRedirect(),urllib.request.HTTPSHandler(context=ssl.create_default_context()))
 path="actions/runs/"+run+"/attempts/1/jobs"
 req=urllib.request.Request(API+path,headers={"Accept":"application/vnd.github+json","Authorization":"Bearer "+token,"X-GitHub-Api-Version":"2022-11-28","User-Agent":"p196-native68-job-clock"})
 with opener.open(req,timeout=10) as response:
  assert response.status==200
  raw=response.read(1048577);assert len(raw)<=1048576
 sample_utc=datetime.datetime.now(datetime.timezone.utc);sample_monotonic=time.monotonic()
 jobs=json.loads(raw);assert type(jobs.get("total_count")) is int and jobs["total_count"]==len(jobs["jobs"]) and 1<=len(jobs["jobs"])<=2
 assert all(x.get("name") in ("native","publish") for x in jobs["jobs"])
 matched=[x for x in jobs["jobs"] if x.get("name")=="native"];assert len(matched)==1
 job=matched[0];assert type(job.get("id")) is int and job["id"]>0 and job.get("run_id")==int(run) and job.get("head_sha")==head
 assert job.get("status")=="in_progress" and job.get("completed_at") is None
 started=datetime.datetime.fromisoformat(job["started_at"].replace("Z","+00:00"));assert started.tzinfo is not None
 elapsed=(sample_utc-started).total_seconds();assert 0<=elapsed<180
 start=sample_monotonic-elapsed-1
 assert math.isfinite(start) and start>0
 record={"schema":"root197-native68-job-clock-v1","repository":REPO,"head":head,"run_id":int(run),"run_attempt":1,
  "native_job_id":job["id"],"native_job_name":"native","native_started_at":job["started_at"],
  "sample_utc":sample_utc.isoformat(),"sample_monotonic":sample_monotonic,"native_started_monotonic":start,
  "job_start_margin_seconds":1,"api":pin(raw),"control":pin(control_bytes),"source":pin(Path(__file__).read_bytes()),
  "status":"ACTUAL_NATIVE_JOB_API_START_BOUND","mathematical_execution_calls":0,"budget_mutations":0}
 save_new(root/"evidence/NATIVE_JOB_API.json",raw);save_new(root/"evidence/NATIVE_JOB_CLOCK.json",encoded(record))
 print(json.dumps({"status":record["status"],"native_job_id":job["id"],"elapsed_seconds_including_margin":elapsed+1}),flush=True)
if __name__=="__main__":main()
