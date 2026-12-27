#!/usr/bin/env python3
"""Prepare only the fixed archive and run the seven unchanged maintenance gates once."""
from pathlib import Path
import argparse,base64,hashlib,json,os,re,signal,subprocess,sys,time

CASE="d64b-post-root130-archive139-ci01"
REPO="taco-jpg/p196-algorithm"
BASE="3e0c7263518870ccc0c21c3b7e2b8156b75a9623"
TREE="18a3510890cd7cee40db569365febfe2ee9eaf21"
ARCHIVE="research/checkpoints/d64b-post-root130-through139"
COMMANDS=[
 ["python3","tools/research_catalog.py","--write"],
 ["python3","tools/research_catalog.py","--check"],
 ["python3","tools/check_references.py","--check"],
 ["python3","tools/audit_checkpoints.py","--check"],
 ["python3","tools/audit_preservation.py","--check"],
 ["python3","tools/check_documentation_language.py","--check"],
 ["python3","tools/verify.py","--changed",BASE]
]
ENV={"PATH":"/usr/bin:/bin","LANG":"C.UTF-8","LC_ALL":"C.UTF-8","TZ":"UTC",
     "GIT_NO_LAZY_FETCH":"1","GIT_TERMINAL_PROMPT":"0","PYTHONDONTWRITEBYTECODE":"1"}

def identity(data):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),
         "sha256":hashlib.sha256(data).hexdigest(),"bytes":len(data)}

def exact(data,pin):
 actual=identity(data)
 assert all(actual[k]==pin[k] for k in ("git_blob","sha256","bytes")),("identity",actual,pin)
 return actual

def rawjson(value):
 return (json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode()

def once(path,data):
 path.parent.mkdir(parents=True,exist_ok=True)
 with path.open("xb") as out:out.write(data);out.flush();os.fsync(out.fileno())

def put(path,value):
 once(path,rawjson(value))

def relative(root,name):
 assert re.fullmatch(r"[A-Za-z0-9._/-]+",name),name
 r=Path(name);assert not r.is_absolute() and ".." not in r.parts and "." not in r.parts,name
 path=(root/r).resolve();path.relative_to(root.resolve())
 return path

def command(argv,cwd,timeout=120):
 out=subprocess.run(argv,cwd=cwd,env=ENV,stdin=subprocess.DEVNULL,
                    stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=timeout)
 if out.returncode:raise RuntimeError("metadata command failed: "+repr(argv)+": "+out.stderr.decode("utf-8",errors="replace")[-2000:])
 return out.stdout

def names(data):
 return [p.decode("utf-8") for p in data.split(b"\0") if p]

def staged_delta(work):
 chunks=names(command(["git","diff","--cached","--name-status","--no-renames","-z",BASE,"--"],work))
 assert len(chunks)%2==0
 return [{"status":chunks[i],"path":chunks[i+1]} for i in range(0,len(chunks),2)]

def check_scope(work,archive_files,outputs):
 expected=set(archive_files)
 allowed=expected|set(outputs)
 delta=staged_delta(work)
 assert delta and len({r["path"] for r in delta})==len(delta)
 assert expected<={r["path"] for r in delta}
 for row in delta:
  assert row["path"] in allowed and row["status"] in ("A","M"),row
  if row["path"] in expected:assert row["status"]=="A",row
  assert not row["path"].endswith(".lean"),row
 assert not command(["git","diff","--name-only","-z","--"],work),"unstaged change"
 assert not command(["git","ls-files","--others","--exclude-standard","-z"],work),"untracked file"
 return delta

def run_gate(number,argv,work,evidence):
 logpath=evidence/"gates"/(str(number).zfill(2)+"_"+Path(argv[1]).stem+".log")
 put(evidence/"gates"/(str(number).zfill(2)+"_dispatch.json"),
     {"gate":number,"argv":argv,"timeout_seconds":1800,"retry":False})
 started=time.monotonic();code=None;timed=False;error=None
 logpath.parent.mkdir(parents=True,exist_ok=True)
 with logpath.open("xb") as log:
  try:
   process=subprocess.Popen(argv,cwd=work,env=ENV,stdin=subprocess.DEVNULL,
                            stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
   try:code=process.wait(timeout=1800)
   except subprocess.TimeoutExpired:
    timed=True
    try:os.killpg(process.pid,signal.SIGKILL)
    except ProcessLookupError:pass
    code=process.wait()
  except BaseException as exc:error=repr(exc)
  log.flush();os.fsync(log.fileno())
 record={"gate":number,"argv":argv,"returncode":code,"wall_timeout":timed,
         "error":error,"seconds":time.monotonic()-started,
         "log":identity(logpath.read_bytes()),"retry":False}
 put(evidence/"gates"/(str(number).zfill(2)+"_raw_result.json"),record)
 print("D64B_ARCHIVE_GATE "+json.dumps(record,separators=(",",":")),flush=True)
 return record

def run(bundle,root):
 bundle=bundle.resolve();root=root.resolve();repo=bundle.parents[2]
 assert not root.exists(),"fresh runtime directory required"
 input_bytes=(bundle/"archive_ci_input.json").read_bytes();p=json.loads(input_bytes)
 assert p["schema"]=="d64b-post-root130-archive-ci-input-v1" and p["case_id"]==CASE
 assert p["repository"]==REPO and p["base_commit"]==BASE and p["base_tree"]==TREE
 assert p["archive_root"]==ARCHIVE and p["commands"]==COMMANDS
 assert p["archive_file_count"]==438 and p["gate_timeout_seconds"]==1800
 assert p["compiler_invocations"]==0 and p["ref_mutations"]==0
 assert os.environ["GITHUB_REPOSITORY"]==REPO and os.environ["GITHUB_EVENT_NAME"]=="push"
 assert os.environ["GITHUB_REF"]=="refs/heads/"+p["branch"] and os.environ["GITHUB_RUN_ATTEMPT"]=="1"
 assert bundle==repo/p["controls_root"]
 head=command(["git","rev-parse","HEAD"],repo).decode().strip()
 assert head==os.environ["GITHUB_SHA"] and re.fullmatch(r"[0-9a-f]{40}",head)
 assert command(["git","show","-s","--format=%P",head],repo).decode().strip()==BASE
 assert command(["git","rev-parse",BASE+"^{tree}"],repo).decode().strip()==TREE
 for name,pin in p["controls"].items():exact(relative(bundle,name).read_bytes(),pin)
 exact(Path(__file__).read_bytes(),p["controls"]["runner.py"])
 assert relative(repo,p["workflow_path"]).read_bytes()==(bundle/"workflow.yml.txt").read_bytes()
 release_bytes=(bundle/"root_archive_release.json").read_bytes();release=json.loads(release_bytes)
 assert release["status"].startswith("PASS") and release["execution_authorized"] is True
 assert release["case_id"]==CASE and release["branch"]==p["branch"] and release["base_commit"]==BASE
 assert release["base_tree"]==TREE and release["commands"]==COMMANDS
 assert release["compiler_invocations"]==0 and release["ref_mutations"]==0 and release["retries"]==0
 exact(input_bytes,release["input"])
 for name in ("runner.py","payload_index.json"):
  assert release["controls"][name]==p["controls"][name]
 assert release["gate_invocations"]==7 and release["archive_file_count"]==438
 index_bytes=(bundle/"payload_index.json").read_bytes();exact(index_bytes,p["controls"]["payload_index.json"])
 index=json.loads(index_bytes)
 assert index["base_commit"]==BASE and index["base_tree"]==TREE and index["archive_root"]==ARCHIVE
 assert index["file_count"]==438 and len(index["files"])==438 and len(index["parts"])==37
 assert [r["part"] for r in index["parts"]]==list(range(1,38))
 assert index["payload"]==p["payload"]
 parts=[]
 for row in index["parts"]:
  data=relative(bundle,row["path"]).read_bytes();exact(data,row["pin"]);parts.append(data)
 payload_bytes=b"".join(parts);exact(payload_bytes,index["payload"]);payload=json.loads(payload_bytes)
 assert payload["base_commit"]==BASE and payload["base_tree"]==TREE and payload["archive_root"]==ARCHIVE
 assert payload["file_count"]==438 and set(payload["files"])==set(index["files"])
 for name,row in payload["files"].items():
  assert row["pin"]==index["files"][name];exact(row["body"].encode("utf-8"),row["pin"])
 root.mkdir();evidence=root/"evidence";evidence.mkdir();work=root/"worktree"
 put(evidence/"invoked.json",{"case_id":CASE,"candidate":head,"base_commit":BASE,"base_tree":TREE,
      "input":identity(input_bytes),"root_release":identity(release_bytes),"runner":identity(Path(__file__).read_bytes()),
      "archive_files":438,"maintenance_gates_requested":7,"compiler_invocations":0,
      "original_evidence_requests":0,"remote_ref_mutations":0,"retries":0})
 command(["git","worktree","add","--detach",str(work),BASE],repo,180)
 assert command(["git","rev-parse","HEAD"],work).decode().strip()==BASE
 assert command(["git","status","--porcelain"],work)==b""
 for name,pin in p["base_tools"].items():exact(relative(work,name).read_bytes(),pin)
 destination=relative(work,ARCHIVE);assert not destination.exists(),"archive already exists at base"
 archive_files=[]
 for name,row in payload["files"].items():
  target=relative(destination,name);once(target,row["body"].encode("utf-8"))
  exact(target.read_bytes(),row["pin"]);archive_files.append(ARCHIVE+"/"+name)
 command(["git","add","--",*archive_files],work)
 outputs=[];delta=check_scope(work,archive_files,outputs)
 put(evidence/"materialization.json",{"archive_root":ARCHIVE,"files":index["files"],"initial_delta":delta,
      "payload":index["payload"],"maintenance_gates_invoked":0,"compiler_invocations":0})
 gates=[]
 for number,argv in enumerate(COMMANDS,1):
  check_scope(work,archive_files,outputs)
  for name,pin in p["base_tools"].items():exact(relative(work,name).read_bytes(),pin)
  row=run_gate(number,argv,work,evidence);gates.append(row)
  if row["returncode"]!=0 or row["wall_timeout"] or row["error"] is not None:
   put(evidence/"result.json",{"status":"STOPPED_AT_FIRST_MAINTENANCE_FAILURE","base_commit":BASE,
       "gates":gates,"compiler_invocations":0,"remote_ref_mutations":0,"retries":0})
   return 1
  if number==1:
   sys.path.insert(0,str(work/"tools"))
   import research_catalog
   assert Path(research_catalog.__file__).resolve()==(work/"tools/research_catalog.py").resolve()
   outputs=[str(x.relative_to(work)) if isinstance(x,Path) and x.is_absolute() else str(x) for x in research_catalog.OUTPUTS]
   assert outputs and len(set(outputs))==len(outputs)
   for name in outputs:
    relative(work,name);assert name.startswith("docs/") and not name.endswith(".lean")
   command(["git","add","--",*outputs],work)
   put(evidence/"catalog_outputs.json",{"authority":p["base_tools"]["tools/research_catalog.py"],"outputs":outputs})
  delta=check_scope(work,archive_files,outputs)
 for name,row in payload["files"].items():exact(relative(destination,name).read_bytes(),row["pin"])
 delta=check_scope(work,archive_files,outputs)
 generated={};file_rows=[]
 for row in delta:
  name=row["path"];data=relative(work,name).read_bytes();pin=identity(data)
  stage=command(["git","ls-files","--stage","--",name],work).decode().rstrip("\n")
  fields=stage.split("\t");assert len(fields)==2 and fields[1]==name
  mode,blob,level=fields[0].split()
  assert mode=="100644" and blob==pin["git_blob"] and level=="0"
  file_rows.append({**row,"mode":mode,"pin":pin})
  if name in outputs:generated[name]={"pin":pin,"encoding":"base64","data":base64.b64encode(data).decode("ascii")}
 put(evidence/"generated_catalog_payload.json",{"schema":"d64b-archive139-generated-catalog-v1",
     "files":generated,"count":len(generated),"base_commit":BASE})
 tree=command(["git","write-tree"],work).decode().strip();assert re.fullmatch(r"[0-9a-f]{40}",tree)
 result={"status":"PASS_SEVEN_UNCHANGED_ARCHIVE_MAINTENANCE_GATES","case_id":CASE,"base_commit":BASE,
         "base_tree":TREE,"candidate":head,"publication_tree":tree,"sole_expected_publication_parent":BASE,
         "gates":gates,"catalog_outputs":outputs,"changed_files":file_rows,"archive_files":438,
         "generated_changed_files":len(generated),"active_lean_changes":0,"registry_changes":0,
         "compiler_invocations":0,"kernel_replays":0,"axiom_audits":0,"remote_ref_mutations":0,
         "commit_created":False,"publication_authorized":False,"P196_status":"UNRESOLVED"}
 put(evidence/"result.json",result)
 print("D64B_ARCHIVE_RESULT "+json.dumps({"status":result["status"],"tree":tree,"changed_files":len(file_rows),
       "archive_files":438,"gates":7,"result":identity(rawjson(result))},separators=(",",":")),flush=True)
 return 0

def main():
 a=argparse.ArgumentParser();a.add_argument("--bundle",required=True);a.add_argument("--work",required=True);v=a.parse_args()
 root=Path(v.work).resolve();preexisting=root.exists()
 try:return run(Path(v.bundle),root)
 except BaseException as exc:
  if preexisting:
   print("D64B_ARCHIVE_FRESH_ROOT_GUARD "+type(exc).__name__,flush=True);return 1
  evidence=root/"evidence";evidence.mkdir(parents=True,exist_ok=True)
  if not (evidence/"wrapper_failure.json").exists():
   put(evidence/"wrapper_failure.json",{"status":"ARCHIVE_WRAPPER_FAILURE","error_type":type(exc).__name__,
       "error":str(exc),"retries":0,"compiler_invocations":0,"remote_ref_mutations":0})
  print("D64B_ARCHIVE_FAILURE "+type(exc).__name__,flush=True);return 1
if __name__=="__main__":sys.exit(main())
