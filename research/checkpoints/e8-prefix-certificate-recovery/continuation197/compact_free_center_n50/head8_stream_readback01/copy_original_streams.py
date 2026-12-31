from pathlib import Path
import argparse, base64, datetime, hashlib, json, os, stat, time, urllib.error, urllib.parse, urllib.request, zipfile

NAMES = ("RESULT.json", "SOLVER_TERMINAL.json", "OUTPUT_MANIFEST.json", "solver.stdout", "solver.stderr")
CHUNK_BYTES = 3072

def pin(b):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}

class NoRedirect(urllib.request.HTTPRedirectHandler):
 def redirect_request(self, req, fp, code, msg, headers, newurl):
  return None

def api_json(opener, repo, token, path):
 req=urllib.request.Request("https://api.github.com/repos/"+repo+"/"+path,
  headers={"Accept":"application/vnd.github+json","Authorization":"Bearer "+token,
           "User-Agent":"p196-root197-original-stream-readback"})
 with opener.open(req,timeout=30) as response:
  raw=response.read(1048577)
 assert len(raw)<=1048576
 return json.loads(raw)

def download_archive(opener, repo, token, artifact, path):
 req=urllib.request.Request("https://api.github.com/repos/"+repo+"/actions/artifacts/"+str(artifact["id"])+"/zip",
  headers={"Accept":"application/vnd.github+json","Authorization":"Bearer "+token,
           "User-Agent":"p196-root197-original-stream-readback"})
 try:
  with opener.open(req,timeout=30):
   raise RuntimeError("Expected authenticated archive redirect")
 except urllib.error.HTTPError as error:
  assert error.code==302
  location=error.headers["Location"]
 u=urllib.parse.urlsplit(location)
 assert u.scheme=="https" and u.hostname and u.username is None and u.password is None
 assert u.port in (None,443) and not u.fragment
 assert any(u.hostname.endswith("."+suffix) for suffix in
  ("blob.core.windows.net","amazonaws.com","actions.githubusercontent.com","githubusercontent.com"))
 want=artifact["archive_pin"]; total=0; digest=hashlib.sha256()
 # The storage request contains no GitHub credential; redirects are disabled.
 req=urllib.request.Request(location,headers={"User-Agent":"p196-root197-original-stream-readback"})
 with opener.open(req,timeout=60) as response, path.open("xb") as output:
  while True:
   block=response.read(min(1048576,want["bytes"]-total+1))
   if not block: break
   total+=len(block)
   assert total<=want["bytes"]
   output.write(block);digest.update(block)
 assert total==want["bytes"] and digest.hexdigest()==want["sha256"]
 path.chmod(0o444)
 return {"bytes":total,"sha256":digest.hexdigest()}

def main():
 ap=argparse.ArgumentParser();ap.add_argument("--root",required=True);a=ap.parse_args()
 root=Path(a.root).resolve()
 assert root==Path(os.environ["RUNNER_TEMP"]).resolve()/"p196-n50-free-center-head8-original-stream-readback01"
 control_path=root/"controls/CONTROL.json"
 assert control_path.is_file() and not control_path.is_symlink()
 control_raw=control_path.read_bytes();control=json.loads(control_raw)
 assert control["schema"]=="p196.n50-original-stream-data-copy-control.v1"
 assert control["status"]=="AUTHORIZED_DATA_ONLY_COPY_ONCE" and control["mode"]=="DATA_ONLY"
 assert control["attempt_id"]=="n50-u0-three-lap-free-center-head8-stream-readback-original01"
 auth=control["authorization"]
 assert isinstance(auth,dict) and auth["schema"]=="p196.data-only-original-stream-authorization.v1"
 assert auth["status"]=="AUTHORIZED_SINGLE_DATA_COPY" and auth["owner"]=="/root"
 assert auth["attempt_id"]==control["attempt_id"] and isinstance(auth["grant_ref"],str) and auth["grant_ref"].strip()
 assert auth["original_artifact_id"]==control["original_solver_evidence"]["artifact"]["id"]
 assert auth["original_reservation"]==control["budget_policy"]["original_reservation"]
 assert auth["maximum_archive_downloads"]==1
 assert auth["maximum_solver_calls"]==auth["maximum_encoder_calls"]==auth["maximum_map_calls"]==auth["maximum_native_proof_calls"]==0
 assert control["maximum_archive_downloads"]==1
 assert control["maximum_solver_calls"]==control["maximum_encoder_calls"]==control["maximum_map_calls"]==control["maximum_native_proof_calls"]==0
 assert control["runtime_or_provider_downloads"]==0 and control["chunk_raw_bytes"]==CHUNK_BYTES
 assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"
 assert os.environ["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm"
 assert os.environ["GITHUB_REF"]=="refs/heads/ci/root197-n50-free-center-head8-stream-readback01"
 entry=json.loads((root/"outputs/ENTRY.json").read_bytes())
 assert entry["status"]=="DATA_ONLY_BOUND" and entry["control_pin"]==pin(control_raw)
 assert entry["reader_pin"]==pin(Path(__file__).read_bytes())
 assert entry["run_id"]==int(os.environ["GITHUB_RUN_ID"]) and entry["head"]==os.environ["GITHUB_SHA"]
 c=control["original_solver_evidence"]
 assert c["repository"]=="taco-jpg/p196-algorithm"
 assert set(c["files"])==set(NAMES) and c["expected_original_solver_calls"]==1
 assert c["run_id"]==52924128067 and c["head_sha"]=="aae4ee6fac6add229bf14a12909d8dcfd1bfd9f3"
 assert isinstance(c["expected_original_status"],str) and c["expected_original_status"]
 assert isinstance(c["expected_original_exit_code"],int)
 assert c["expected_original_solver_status"] is None or isinstance(c["expected_original_solver_status"],str)
 assert c["expected_original_formal_exclusion"] is None or isinstance(c["expected_original_formal_exclusion"],bool)
 assert set(c["expected_original_optional_keys"])<=set(("solver_status","formal_exclusion"))
 assert c["run_id"]!=entry["run_id"]
 started=datetime.datetime.now(datetime.timezone.utc).isoformat();clock=time.monotonic()
 with (root/"ARCHIVE_READ_LATCH.json").open("x",encoding="utf-8") as f:
  json.dump({"attempt_id":control["attempt_id"],"original_artifact_id":c["artifact"]["id"],
   "started_utc":started,"maximum_archive_downloads":1,"automatic_retry":False},f,sort_keys=True)
 opener=urllib.request.build_opener(NoRedirect())
 token=os.environ["GH_TOKEN"]
 run=api_json(opener,c["repository"],token,"actions/runs/"+str(c["run_id"]))
 assert run["id"]==c["run_id"] and run["run_attempt"]==c["run_attempt"]==1
 assert run["head_sha"]==c["head_sha"] and run["head_branch"]==c["head_branch"]
 assert run["repository"]["id"]==c["repository_id"] and run["repository"]["full_name"]==c["repository"]
 assert run["status"]=="completed" and run["conclusion"]==c["expected_original_run_conclusion"]
 artifact=api_json(opener,c["repository"],token,"actions/artifacts/"+str(c["artifact"]["id"]))
 assert artifact["id"]==c["artifact"]["id"] and artifact["name"]==c["artifact"]["name"]
 assert artifact["size_in_bytes"]==c["artifact"]["archive_pin"]["bytes"] and artifact["expired"] is False
 assert artifact["digest"]=="sha256:"+c["artifact"]["archive_pin"]["sha256"]
 assert artifact["workflow_run"]["id"]==c["run_id"] and artifact["workflow_run"]["head_sha"]==c["head_sha"]
 assert artifact["workflow_run"]["repository_id"]==c["repository_id"]
 archive=root/"ORIGINAL_ARTIFACT.zip"
 archive_pin=download_archive(opener,c["repository"],token,c["artifact"],archive)
 raws={}
 with zipfile.ZipFile(archive) as z:
  infos=z.infolist()
  assert len(infos)==len({info.filename for info in infos})
  for name in NAMES:
   member=c["member_prefix"]+name
   selected=[info for info in infos if info.filename==member]
   assert len(selected)==1
   info=selected[0];want=c["files"][name]
   assert not info.is_dir() and not (info.flag_bits&1)
   assert stat.S_IFMT(info.external_attr>>16) in (0,stat.S_IFREG)
   assert info.file_size==want["bytes"]
   with z.open(info,"r") as f: raw=f.read(want["bytes"]+1)
   assert pin(raw)==want
   raw.decode("utf-8")
   raws[name]=raw
 r=json.loads(raws["RESULT.json"]);m=json.loads(raws["OUTPUT_MANIFEST.json"]);terminal=json.loads(raws["SOLVER_TERMINAL.json"])
 assert r["attempt_id"]==m["attempt_id"]==c["attempt_id"]
 assert r["solver_calls"]==1 and r.get("solver_status")==c["expected_original_solver_status"]
 assert r["status"]==c["expected_original_status"] and r.get("formal_exclusion") is c["expected_original_formal_exclusion"]
 assert sorted(key for key in ("solver_status","formal_exclusion") if key in r)==sorted(c["expected_original_optional_keys"])
 assert r["output_manifest_pin"]==c["files"]["OUTPUT_MANIFEST.json"]
 assert r["terminal"]==terminal and terminal["exit_code"]==c["expected_original_exit_code"]
 assert terminal["status"]==c["expected_original_terminal_status"]
 assert terminal["stdout"]==c["files"]["solver.stdout"] and terminal["stderr"]==c["files"]["solver.stderr"]
 for name in ("SOLVER_TERMINAL.json","solver.stdout","solver.stderr"):
  found=[x for x in m["outputs"] if x["relative_path"]==name]
  assert len(found)==1 and found[0]["pin"]==c["files"][name]
 output=root/"outputs/original";output.mkdir(parents=True,exist_ok=False);copied=[]
 for name in NAMES:
  raw=raws[name];want=c["files"][name];dest=output/name
  with dest.open("xb") as f:f.write(raw)
  dest.chmod(0o444)
  assert pin(dest.read_bytes())==want
  copied.append({"original_member":c["member_prefix"]+name,"retained_member":dest.relative_to(root).as_posix(),"pin":want})
 exported=[]
 for name in NAMES:
  raw=raws[name];chunks=[raw[i:i+CHUNK_BYTES] for i in range(0,len(raw),CHUNK_BYTES)] or [b""]
  begin={"record":"P196_ORIGINAL_FILE_BEGIN","name":name,"original_member":c["member_prefix"]+name,"pin":c["files"][name],"chunks":len(chunks),"encoding":"base64"}
  exported.append(begin)
  for i,chunk in enumerate(chunks):
   exported.append({"record":"P196_ORIGINAL_FILE_CHUNK","name":name,"index":i,"chunks":len(chunks),"data":base64.b64encode(chunk).decode("ascii")})
  exported.append({"record":"P196_ORIGINAL_FILE_END","name":name,"chunks":len(chunks),"pin":c["files"][name]})
 export_raw=("".join(json.dumps(x,separators=(",",":"),sort_keys=True)+"\n" for x in exported)).encode("utf-8")
 export_path=root/"outputs/STREAM_EXPORT.jsonl"
 with export_path.open("xb") as f:f.write(export_raw)
 assert export_path.read_bytes()==export_raw
 receipt={"schema":"p196.n50-original-stream-data-copy-receipt.v1","status":"EXACT_ORIGINAL_BYTES_COPIED_NO_PROJECT_EXECUTION",
  "attempt_id":control["attempt_id"],"original_artifact":c["artifact"],"archive_readback":archive_pin,
  "original_run_id":c["run_id"],"original_head":c["head_sha"],"original_attempt_id":c["attempt_id"],
  "original_outcome":r["status"],"original_solver_calls":r["solver_calls"],"original_exit_code":terminal["exit_code"],
  "original_paths_or_bytes_rewritten":False,"copied":copied,"stream_export_pin":pin(export_raw),
  "control_pin":pin(control_raw),"reader_pin":pin(Path(__file__).read_bytes()),"entry_pin":pin((root/"outputs/ENTRY.json").read_bytes()),
  "readback_run_id":entry["run_id"],"readback_head":entry["head"],"started_utc":started,
  "ended_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"data_copy_wall_seconds":time.monotonic()-clock,
  "new_solver_calls":0,"new_encoder_calls":0,"new_map_calls":0,"new_native_calls":0,
  "archive_download_attempts":1,"runtime_or_provider_downloads":0,"budget_policy":control["budget_policy"]}
 receipt_path=root/"outputs/COPY_RECEIPT.json"
 with receipt_path.open("x",encoding="utf-8") as f:f.write(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
 for record in exported:print(json.dumps(record,separators=(",",":"),sort_keys=True),flush=True)
 receipt_raw=receipt_path.read_bytes()
 receipt_chunks=[receipt_raw[i:i+CHUNK_BYTES] for i in range(0,len(receipt_raw),CHUNK_BYTES)]
 for i,chunk in enumerate(receipt_chunks):
  print(json.dumps({"record":"P196_DATA_COPY_RECEIPT_CHUNK","index":i,"chunks":len(receipt_chunks),
   "pin":pin(receipt_raw),"data":base64.b64encode(chunk).decode("ascii")},separators=(",",":"),sort_keys=True),flush=True)
 print(json.dumps({"record":"P196_ORIGINAL_COPY_COMPLETE","status":receipt["status"],"copied":len(copied),
  "receipt_pin":pin(receipt_path.read_bytes()),"export_pin":pin(export_raw),"new_solver_calls":0}),flush=True)

if __name__=="__main__":
 try:main()
 except Exception as error:
  raise SystemExit("DATA_ONLY_READBACK_FAILED:"+type(error).__name__) from None
