#!/usr/bin/env python3
"""Local execution envelope; original Root94 controller and every proof input remain unchanged."""
import argparse,datetime,hashlib,json,os,pathlib,shutil,subprocess,time,uuid
HERE=pathlib.Path(__file__).resolve().parent
ROOT=pathlib.Path("/workspace/scratch/02f47ca1bccf/p196-root95-local3-git149")
TEMP=pathlib.Path("/workspace/scratch/02f47ca1bccf/p196-root95-local3-attempt149")
OUT=TEMP/"r94-evidence"
PACKET="research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c364-local148189-three"
SYSROOT=pathlib.Path("/workspace/shared/p196-d13-recovery641/runtime/lean4")
CACHE=pathlib.Path("/workspace/shared/p196-d13-recovery641/runtime/checker")
RECOVERY=pathlib.Path("/workspace/scratch/02f47ca1bccf/p196-root95-runtime-recovery147")
SOURCE="1ce9da9cf063584d7947a3a33628f3c7bf1a25a4"
BASE="65c04074009dfc15152cc169b9ed002d34653964"
CONTROLLER={"bytes":55535,"sha256":"bb082393b433275abef6f4c4efcd875d7b1a0e69bd8197b73c7cec55392ab437","git_blob":"32644a957cf0927f84571acf2e85bb130071a653"}
def pin(path):
 p=pathlib.Path(path)
 with p.open("rb") as f:
  n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b"blob "+str(n).encode()+b"\0")
  for b in iter(lambda:f.read(1024*1024),b""):s.update(b);g.update(b)
 return {"bytes":n,"sha256":s.hexdigest(),"git_blob":g.hexdigest()}
def save(path,value):
 path.parent.mkdir(parents=True,exist_ok=True);path.write_text(json.dumps(value,indent=2)+"\n")
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def environment(config,proof=False):
 e=os.environ.copy()
 for k in ["LEAN4CHECKER","GITHUB_EVENT_NAME"]:e.pop(k,None)
 e.update({"GITHUB_WORKSPACE":str(ROOT),"RUNNER_TEMP":str(TEMP),"GITHUB_SHA":SOURCE,
  "BASE_COMMIT":BASE,"GITHUB_REF_NAME":"research/serotine94-ten-seventeen-one-verify-20261224",
  "GITHUB_RUN_ID":config["local_execution_id"],"GITHUB_RUN_ATTEMPT":"1","P196_PACKET":PACKET,
  "P196_EXPECTED_MANIFEST_SHA256":"33937a526e1eb52f779058ee46283ff0d19e74bbc9e241bb49c3329ecc6f4ceb",
  "LEAN_NUM_THREADS":"1","KERNEL_REPLAY_JOBS":"1","KERNEL_REPLAY_BATCH_SIZE":"1",
  "KERNEL_REPLAY_BUDGET_MIN":"19","PYTHONDONTWRITEBYTECODE":"1","LEAN_SYSROOT":str(SYSROOT),
  "PATH":str(SYSROOT/"bin")+os.pathsep+os.environ.get("PATH","/usr/bin:/bin"),
  "LD_LIBRARY_PATH":str(SYSROOT/"lib/lean")+os.pathsep+str(SYSROOT/"lib")})
 if proof:e["LEAN4CHECKER"]=str(ROOT/"lean/.lake/lean4checker/.lake/build/bin/lean4checker")
 return e
def run_stage(name,argv,config,proof=False):
 record={"name":name,"command":argv,"cwd":str(ROOT),"started_at":now(),"execution_backend":"local"}
 start=time.monotonic()
 with (OUT/("local-"+name+"-stdout.log")).open("xb") as stdout,(OUT/("local-"+name+"-stderr.log")).open("xb") as stderr:
  process=subprocess.run(argv,cwd=ROOT,env=environment(config,proof),stdout=stdout,stderr=stderr)
 record.update(returncode=process.returncode,elapsed_seconds=time.monotonic()-start,finished_at=now())
 save(OUT/("local-"+name+"-outcome.json"),record)
 print(json.dumps(record),flush=True)
 return record
def tools_reuse(config):
 assert pin(ROOT/PACKET/"run_gate.py")==CONTROLLER
 dest=ROOT/"lean/.lake/lean4checker";assert not dest.exists()
 shutil.copytree(CACHE,dest,symlinks=True)
 cache_rows=[]
 for p in sorted(CACHE.rglob("*")):
  if p.is_file():
   q=dest/p.relative_to(CACHE)
   assert pin(p)==pin(q),str(p)
   cache_rows.append({"path":p.relative_to(CACHE).as_posix(),**pin(q)})
 save(OUT/"checker-cache-file-manifest.json",{"schema":"p196-observed-exact-checker-cache-v1","files":cache_rows})
 historical=ROOT/"research/checkpoints/serotine94-ten-seventeen-six-20261224/evidence/c359-local148189-four/run-52640790880-1/official-checker-identity.json"
 assert pin(historical)=={"bytes":233,"sha256":"e808b4d29bce71a5a8445968d830c0a92ef3a653c2ea8eca37816f0cb847a9f0","git_blob":"f7fb47a5ef1acc3dd90ee5b224c48920edca367b"}
 identity=json.loads(historical.read_text())
 observed=pin(dest/".lake/build/bin/lean4checker")
 assert observed["bytes"]==154840392 and observed["sha256"]=="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
 assert identity["executable_sha256"]==observed["sha256"]
 assert identity["source_commit"]=="e11f65c651edd58d68ba260015d2bfde5102cd7f"
 assert identity["toolchain"]=="leanprover/lean4:v4.19.0"
 save(OUT/"official-checker-identity.json",identity)
 required={"bin/lean":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023","lib/lean/libleanshared.so":"2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d"}
 observed_runtime={n:pin(SYSROOT/n)["sha256"] for n in required};assert observed_runtime==required
 version=subprocess.check_output([str(SYSROOT/"bin/lean"),"--version"],env=environment(config),text=True).strip()
 assert version=="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
 save(OUT/"runtime-identity.json",{"files":observed_runtime,"version":version})
 prior=RECOVERY/"runtime-evidence/RUNTIME_VERIFICATION.json"
 prior_receipt=json.loads(prior.read_text())
 assert prior_receipt["status"]=="PASS_EXACT_PINNED_RUNTIME_RECOVERED"
 assert prior_receipt["checker"]==observed
 shutil.copyfile(prior,OUT/"existing-runtime-cache-custody.json")
 save(OUT/"tooling-reuse.json",{"schema":"p196-local-tooling-reuse-v1","execution_backend":"local",
  "observed_at":now(),"existing_runtime_cache_commit":"1358f0ee89fda771142766cd1a4cebe7cb88261b",
  "existing_runtime_cache_receipt":pin(prior),"complete_checker_cache_manifest":pin(OUT/"checker-cache-file-manifest.json"),
  "historical_checker_identity":pin(historical),"fresh_checker_observation":observed,
  "fresh_runtime_observation":observed_runtime,"source_commit_attribution":"Inherited from authenticated identical binary and existing pinned cache build custody; no new checker build.",
  "download_performed":False,"checker_build_performed":False,"official_checker_command_invoked":False,
  "collection_qualification":"Original controller tooling-byte-omission.json names a documentary build log. This attempt reuses the exact cache and has no new download/build log."})
def prepare():
 assert not OUT.exists()
 OUT.mkdir(parents=True)
 config={"execution_backend":"local","github_run_id":None,"github_job_id":None,"remote_ref":None,
  "checkout_mode":"detached_sparse_exact_all_manifest_files","source_commit":SOURCE,
  "comparison_base":BASE,"local_execution_id":"local-root95-c369-149-"+uuid.uuid4().hex,
  "local_attempt":1,"created_at":now(),"operator":"Root95","original_controller":CONTROLLER,
  "manifest_file_count":1225,"historical_configured_ref_label_only":"research/serotine94-ten-seventeen-one-verify-20261224",
  "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"original_handoff_blob":"1a5ca648119025e3a249e17d9b09a4b4fd6ed1df"}
 assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()==SOURCE
 assert subprocess.run(["git","symbolic-ref","-q","HEAD"],cwd=ROOT,stdout=subprocess.DEVNULL).returncode==1
 subprocess.run(["git","cat-file","-e",BASE+"^{commit}"],cwd=ROOT,check=True)
 assert pin(ROOT/PACKET/"run_gate.py")==CONTROLLER
 save(OUT/"local-execution-provenance.json",config);save(TEMP/"config.json",config)
 shutil.copyfile(HERE/"local_envelope.py",OUT/"local_envelope.py")
 shutil.copyfile(HERE/"binding.py",OUT/"binding.py")
 shutil.copyfile(HERE/"HANDOFF.md",OUT/"HANDOFF.md")
 stages=[("binding",["python3","-B",str(HERE/"binding.py")]),
  ("preflight",["python3","-B",str(ROOT/PACKET/"run_gate.py"),"preflight"]),
  ("fixture",["python3","-B",str(ROOT/"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c269-legacy-r1-transport-offline-synthetic-tests.py.txt"),str(ROOT/"research/checkpoints/serotine94-ten-seventeen-six-20261224/inputs/c269-legacy-r1-git-blob-transport.py")]),
  ("restore",["python3","-B",str(ROOT/PACKET/"run_gate.py"),"restore"])]
 for name,argv in stages:
  r=run_stage(name,argv,config)
  assert r["returncode"]==0,name
 shutil.copyfile(OUT/"local-fixture-stdout.log",OUT/"legacy-r1-transport-synthetic-tests.json")
 tools_reuse(config)
 save(OUT/"LOCAL_PREPARATION.json",{"status":"READY_FOR_UNCHANGED_VERIFY","native_targets_started":0,"observed_at":now(),"local_execution_id":config["local_execution_id"]})
 print("LOCAL_PREPARATION_READY",flush=True)
def verify_collect():
 config=json.loads((TEMP/"config.json").read_text())
 assert json.loads((OUT/"LOCAL_PREPARATION.json").read_text())["status"]=="READY_FOR_UNCHANGED_VERIFY"
 assert not (OUT/"local-verify-outcome.json").exists() and not (OUT/"dependency-scheduler.json").exists()
 assert pin(ROOT/PACKET/"run_gate.py")==CONTROLLER
 verify=run_stage("verify",["python3","-B",str(ROOT/PACKET/"run_gate.py"),"verify"],config,True)
 collect=run_stage("collect",["python3","-B",str(ROOT/PACKET/"run_gate.py"),"collect"],config,True)
 outcomes={"execution_backend":"local","local_execution_id":config["local_execution_id"],"local_attempt":1,
  "source_commit":SOURCE,"github_run_id":None,"github_job_id":None,"remote_ref":None,
  "verify":verify,"collect":collect,"finished_at":now(),"p196":"UNRESOLVED"}
 for name in ["binding","preflight","fixture","restore"]:outcomes[name]=json.loads((OUT/("local-"+name+"-outcome.json")).read_text())
 save(OUT/"local-outcomes.json",outcomes)
 index={p.relative_to(OUT).as_posix():pin(p) for p in sorted(OUT.rglob("*")) if p.is_file() and not p.is_symlink()}
 save(OUT/"LOCAL_FINAL_EXHAUSTIVE_INDEX.json",index)
 print(json.dumps({"verify_returncode":verify["returncode"],"collect_returncode":collect["returncode"],"files":len(index),"bytes":sum(x["bytes"] for x in index.values()),"local_execution_id":config["local_execution_id"]}),flush=True)
 return 0 if verify["returncode"]==collect["returncode"]==0 else 1
if __name__=="__main__":
 p=argparse.ArgumentParser();p.add_argument("phase",choices=["prepare","verify_collect"]);args=p.parse_args()
 if args.phase=="prepare":prepare()
 else:raise SystemExit(verify_collect())
