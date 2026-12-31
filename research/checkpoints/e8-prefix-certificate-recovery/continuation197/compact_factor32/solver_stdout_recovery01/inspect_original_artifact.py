#!/usr/bin/env python3
"""Recover exact original Factor32 stdout from one ZIP; execute no archived member."""
from pathlib import Path
import argparse, datetime, hashlib, json, os, re, stat, sys, time, urllib.error, urllib.parse, urllib.request, zipfile

FIXED=json.loads(r'''{"repository":"taco-jpg/p196-algorithm","attempt":"r32-u0-t240-terminal12-family-original-stdout-recovery01","solver":"r32-u0-t240-terminal12-family-local-factor-cadical-original01","root":"p196-factor32-original-stdout-recovery01","ref":"refs/heads/ci/root197-factor32-stdout-recovery01","packet":"research/checkpoints/e8-prefix-certificate-recovery/continuation197/compact_factor32/solver_stdout_recovery01/","workflow":".github/workflows/root197-factor32-stdout-recovery01.yml","preparation_message":"research(root197): prepare factor32 original stdout recovery01","activation_message":"ci(root197): recover factor32 original stdout data only01","output_artifact_prefix":"root197-factor32-stdout-recovery","original_run_id":52948857875,"original_head":"8c88c28c4a6ed7418541ec986a8b522d3c8da7cb","original_artifact_id":18324003685,"original_artifact_name":"root197-factor32-native-52948857875-attempt-1","original_archive_bytes":735388149,"original_archive_sha256":"958d544aad1bdd8791a27f57a81536288df6362cd4e534f00ce98aecdcb877b7","stdout_pin":{"git_blob":"979fc3d41d341994b7ef59706f990c18d297d8fe","bytes":158696,"sha256":"42fc92624b1e13b92cf298ae4628ad276a00d8df0fab2dbeacdf95db544ad580"}}''')
FILES=json.loads(r'''{"result":"RESULT.json","terminal":"SOLVER_TERMINAL.json","manifest":"OUTPUT_MANIFEST.json","stdout":"solver.stdout","stderr":"solver.stderr"}''')
RECEIPTS=["result","terminal","manifest"]
LIMITS={"archive_bytes":2147483648,"uncompressed_bytes":4294967296,"members":4096,
        "member_name_bytes":512,"json_bytes":8388608,"report_bytes":4194304}
CALLS={"maximum_archive_downloads":1,"maximum_encoder_calls":0,"maximum_solver_calls":0,
       "maximum_map_calls":0,"maximum_renderer_calls":0,"maximum_native_proof_calls":0,
       "maximum_runtime_probes":0,"maximum_provider_calls":0,"separate_runtime_or_provider_downloads":0}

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
 return json.loads(raw), raw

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
 git_digest=hashlib.sha1(b"blob "+str(want["bytes"]).encode()+b"\0")
 # The storage request contains no GitHub credential; redirects are disabled.
 req=urllib.request.Request(location,headers={"User-Agent":"p196-root197-original-stream-readback"})
 with opener.open(req,timeout=60) as response, path.open("xb") as output:
  while True:
   block=response.read(min(1048576,want["bytes"]-total+1))
   if not block: break
   total+=len(block)
   assert total<=want["bytes"]
   output.write(block);digest.update(block);git_digest.update(block)
 assert total==want["bytes"] and digest.hexdigest()==want["sha256"]
 path.chmod(0o444)
 return {"git_blob":git_digest.hexdigest(),"bytes":total,"sha256":digest.hexdigest()}


def need(value,message):
 if not value: raise ValueError(message)

def valid_pin(value):
 return (isinstance(value,dict) and set(value)=={"git_blob","bytes","sha256"}
  and type(value["bytes"]) is int and value["bytes"]>=0
  and re.fullmatch(r"[0-9a-f]{40}",value["git_blob"] or "") is not None
  and re.fullmatch(r"[0-9a-f]{64}",value["sha256"] or "") is not None)

def safe_path(value):
 return (isinstance(value,str) and bool(value) and not value.startswith("/")
  and "\\" not in value and all(ord(ch)>=32 and ord(ch)!=127 for ch in value)
  and len(value.encode("utf-8"))<=LIMITS["member_name_bytes"]
  and all(part not in ("",".","..") for part in value.split("/")))

def save_raw(path,raw):
 with path.open("xb") as handle:
  handle.write(raw);handle.flush();os.fsync(handle.fileno())
 path.chmod(0o444)
 need(path.read_bytes()==raw,"output full readback")
 return pin(raw)

def save_json(path,value):
 return save_raw(path,(json.dumps(value,sort_keys=True,indent=2,ensure_ascii=False)+"\n").encode("utf-8"))

def member_bytes(z,info,wanted,collect=False):
 need(not info.is_dir() and (wanted is None or (valid_pin(wanted) and info.file_size==wanted["bytes"])),"member size/type")
 need(not (info.flag_bits&1) and stat.S_IFMT(info.external_attr>>16) in (0,stat.S_IFREG),"member storage type")
 if collect: need(info.file_size<=LIMITS["json_bytes"],"bounded JSON receipt")
 h1=hashlib.sha1(b"blob "+str(info.file_size).encode()+b"\0");h256=hashlib.sha256();total=0;parts=[]
 with z.open(info,"r") as stream:
  while True:
   block=stream.read(1048576)
   if not block:break
   total+=len(block);need(total<=info.file_size,"member overrun")
   h1.update(block);h256.update(block)
   if collect:parts.append(block)
 need(total==info.file_size,"complete member read")
 actual={"git_blob":h1.hexdigest(),"bytes":total,"sha256":h256.hexdigest()}
 need(wanted is None or actual==wanted,"member whole Git/size/SHA256")
 return b"".join(parts) if collect else actual

def inspect(root,state):
 controls=root/"controls";out=root/"outputs"
 raw=(controls/"CONTROL.json").read_bytes();c=json.loads(raw)
 need(c["schema"]=="p196.local-factor.original-stdout-control.v1"
  and c["status"]=="AUTHORIZED_DATA_ONLY_INSPECTION_ONCE" and c["mode"]=="DATA_ONLY","held control")
 need(c["fixed"]==FIXED and c["limits"]==LIMITS and c["call_limits"]==CALLS,"exact selected interface")
 need(c["reader_pin"]==pin(Path(__file__).read_bytes()),"reader whole pin")
 need(os.environ["GITHUB_REPOSITORY"]==FIXED["repository"]
  and os.environ["GITHUB_REF"]==FIXED["ref"] and os.environ["GITHUB_RUN_ATTEMPT"]=="1","host identity")
 entry_raw=(out/"ENTRY.json").read_bytes();entry=json.loads(entry_raw)
 need(entry["status"]=="DATA_ONLY_BOUND" and entry["control_pin"]==pin(raw)
  and entry["reader_pin"]==c["reader_pin"] and entry["head"]==os.environ["GITHUB_SHA"]
  and entry["run_id"]==int(os.environ["GITHUB_RUN_ID"]),"exact entry")
 for name,key in (("SOURCE_PEER.json","source_peer"),("ORIGINAL_INTAKE.json","original_intake"),("BUDGET_BEFORE.json","budget_before")):
  need(valid_pin(c[key]) and pin((controls/name).read_bytes())==c[key],"bound original metadata "+name)
 auth=c["authorization"];original=c["original_solver"];policy=c["budget_policy"]
 need(valid_pin(original["artifact_list_response_pin"])
  and pin((controls/"ARTIFACT_LIST_RESPONSE.json").read_bytes())==original["artifact_list_response_pin"],"preserved connector artifact-list provenance")
 need(c["generated_counts"] is None and c["actual_member_names"] is None,"no speculative counts or ZIP member names")
 need(auth["schema"]=="p196.local-factor.data-inspection-authorization.v1"
  and auth["status"]=="AUTHORIZED_ONE_ORIGINAL_ARTIFACT_READ" and auth["owner"]=="/root","Root grant")
 need(isinstance(auth["grant_ref"],str) and auth["grant_ref"].strip()
  and auth["attempt_id"]==FIXED["attempt"] and auth["call_limits"]==CALLS,"one data-only grant")
 need(auth["original_artifact_id"]==original["artifact"]["id"]
  and auth["original_run_id"]==original["run_id"] and auth["original_head"]==original["head_sha"]
  and auth["original_intake"]==c["original_intake"] and auth["source_peer"]==c["source_peer"],"grant evidence")
 need(original["repository"]==FIXED["repository"] and original["solver_attempt_id"]==FIXED["solver"]
  and original["run_attempt"]==1 and original["run_id"]==FIXED["original_run_id"]
  and original["run_id"]!=entry["run_id"] and type(original["repository_id"]) is int
  and original["head_sha"]==FIXED["original_head"],"original solver identity")
 need(original["head_branch"]=="ci/root197-factor32-native01","original solver branch")
 need(set(original["receipt_pins"])==set(RECEIPTS)
  and all(valid_pin(x) for x in original["receipt_pins"].values()),"all three preserved original receipt pins")
 artifact_spec=original["artifact"];archive_want=artifact_spec["archive_pin"]
 need(artifact_spec["id"]==FIXED["original_artifact_id"]
  and artifact_spec["name"]==FIXED["original_artifact_name"]
  and archive_want=={"bytes":FIXED["original_archive_bytes"],"sha256":FIXED["original_archive_sha256"]}
  and 0<archive_want["bytes"]<=LIMITS["archive_bytes"],"exact original final artifact")
 budget=json.loads((controls/"BUDGET_BEFORE.json").read_bytes())
 need(budget["original_seconds"]==19800 and budget["reserved_unmeasured_seconds"]==1281
  and budget["next_debit_seconds"]==13138 and budget["next_remaining_seconds"]==6662
  and budget["active_original_reservations"]==[],"unchanged original solver budget")
 need(policy["status"]=="PRESERVE_SETTLED_ORIGINAL_ALLOWANCE_NO_RESET"
  and policy["original_seconds"]==19800 and policy["reserved_unmeasured_seconds"]==1281
  and policy["original_solver_budget"]==c["budget_before"],"same original allowance")
 need(policy["original_reserved_seconds"]==budget["next_remaining_seconds"]==6662
  and policy["solver_charge_seconds"]==1248
  and type(policy["intervening_original_debit_seconds"]) is int and policy["intervening_original_debit_seconds"]>=0
  and policy["remaining_before_inspection_seconds"]==5414-policy["intervening_original_debit_seconds"]
  and policy["remaining_before_inspection_seconds"]>=1201,"actual settled solver debit and held read ceiling")
 need(policy["job_ceiling_seconds"]=={"original":600,"cleanup":600,"timestamp_allowance":1,"sum_without_queue_gaps":1201}
  and policy["queue_gaps_are_bounded"] is False and policy["available_for_other_native_entries"]==0
  and policy["fresh_budget_created"] is False,"no budget reset")
 current_raw=(controls/"CURRENT_BUDGET.json").read_bytes();current=json.loads(current_raw)
 need(valid_pin(policy["current_budget_before"]) and pin(current_raw)==policy["current_budget_before"],"exact current original ledger")
 need(current["original_seconds"]==19800 and current["reserved_unmeasured_seconds"]==1281
  and current["active_original_reservations"]==[] and policy["solver_charge_already_settled"] is True
  and current["next_debit_seconds"]+current["next_remaining_seconds"]==19800
  and current["next_remaining_seconds"]==policy["remaining_before_inspection_seconds"]==policy["reserved_seconds"],"settled solver debit is not charged twice")
 state["stage"]="original API identity"
 with (root/"ARCHIVE_READ_LATCH.json").open("x",encoding="utf-8") as handle:
  json.dump({"attempt_id":FIXED["attempt"],"artifact_id":artifact_spec["id"],"maximum_archive_downloads":1,"automatic_retry":False},handle,sort_keys=True)
 opener=urllib.request.build_opener(NoRedirect());token=os.environ["GH_TOKEN"]
 run,run_raw=api_json(opener,FIXED["repository"],token,"actions/runs/"+str(original["run_id"]))
 save_raw(out/"ORIGINAL_RUN_METADATA.json",run_raw)
 need(run["id"]==original["run_id"] and run["run_attempt"]==1 and run["head_sha"]==original["head_sha"]
  and run["head_branch"]==original["head_branch"] and run["status"]=="completed" and run["conclusion"]=="success"
  and run["repository"]["id"]==original["repository_id"] and run["repository"]["full_name"]==FIXED["repository"],"actual original solver run")
 artifact,artifact_raw=api_json(opener,FIXED["repository"],token,"actions/artifacts/"+str(artifact_spec["id"]))
 save_raw(out/"ORIGINAL_ARTIFACT_METADATA.json",artifact_raw)
 need(artifact["id"]==artifact_spec["id"] and artifact["name"]==artifact_spec["name"] and artifact["expired"] is False
  and artifact["size_in_bytes"]==archive_want["bytes"] and artifact["digest"]=="sha256:"+archive_want["sha256"],"actual original artifact")
 need(artifact["workflow_run"]["id"]==original["run_id"] and artifact["workflow_run"]["head_sha"]==original["head_sha"]
  and artifact["workflow_run"]["repository_id"]==original["repository_id"],"artifact original head")
 expires=datetime.datetime.fromisoformat(artifact["expires_at"].replace("Z","+00:00"))
 need(expires.tzinfo is not None and expires>datetime.datetime.now(datetime.timezone.utc),"unexpired original artifact")
 state["stage"]="single original archive download";state["archive_download_attempts"]=1
 archive=root/"ORIGINAL_ARTIFACT.zip";archive_pin=download_archive(opener,FIXED["repository"],token,artifact_spec,archive)
 state["archive_pin"]=archive_pin;state["stage"]="actual ZIP inventory"
 with zipfile.ZipFile(archive) as z:
  infos=z.infolist()
  need(0<len(infos)<=LIMITS["members"] and len(infos)==len({x.filename for x in infos}),"unique bounded actual ZIP inventory")
  need(sum(x.file_size for x in infos)<=LIMITS["uncompressed_bytes"],"bounded declared original bytes")
  inventory=[]
  for info in infos:
   normalized=info.filename[:-1] if info.is_dir() else info.filename
   need(safe_path(normalized) and info.file_size>=0 and info.compress_size>=0,"safe actual ZIP name")
   need(not (info.flag_bits&1) and info.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED),"unencrypted original ZIP")
   need(stat.S_IFMT(info.external_attr>>16) in (0,stat.S_IFREG,stat.S_IFDIR),"no special original member")
   inventory.append({"member":info.filename,"directory":info.is_dir(),"bytes":info.file_size,
    "compressed_bytes":info.compress_size,"compression":info.compress_type,"crc32":format(info.CRC,"08x"),
    "external_attr":info.external_attr,"header_offset":info.header_offset})
   if not info.is_dir():inventory[-1]["pin"]=member_bytes(z,info,None)
  save_json(out/"ZIP_INVENTORY.json",inventory)
  by_name={x.filename:x for x in infos}
  suffix=FIXED["solver"]+"/OUTPUT_MANIFEST.json"
  candidates=[x for x in infos if not x.is_dir() and
   (x.filename==suffix or x.filename.endswith("/"+suffix))]
  need(len(candidates)==1,"unique actual original solver manifest suffix")
  mi=candidates[0];prefix=mi.filename[:-len("OUTPUT_MANIFEST.json")]
  selected={}
  for role,name in FILES.items():
   member=prefix+name
   need(member in by_name and not by_name[member].is_dir(),"actual selected original member "+role)
   want=original["receipt_pins"].get(role)
   if role=="stdout":want=FIXED["stdout_pin"]
   selected[role]=member_bytes(z,by_name[member],want,True)
  actual={role:pin(data) for role,data in selected.items()}
  manifest=json.loads(selected["manifest"]);result=json.loads(selected["result"]);terminal=json.loads(selected["terminal"])
  need(manifest["schema"]=="p196.local-factor.original-solver-output-manifest.v1"
   and manifest["attempt_id"]==FIXED["solver"] and isinstance(manifest["outputs"],list)
   and manifest["original_receipt_paths_rewritten"] is False and manifest["cleanup_performed"] is False,"complete original solver manifest")
  manifest_map={};inventory_pins={x["member"]:x["pin"] for x in inventory if not x["directory"]}
  for row in manifest["outputs"]:
   rel=row["relative_path"]
   need(safe_path(rel) and rel not in manifest_map and valid_pin(row["pin"]),"unique original manifest row")
   need(prefix+rel in inventory_pins and inventory_pins[prefix+rel]==row["pin"],"full original manifest/member hash join")
   manifest_map[rel]=row["pin"]
  need("RESULT.json" not in manifest_map and "OUTPUT_MANIFEST.json" not in manifest_map,"original manifest self exclusions")
  need(result["schema"]=="p196.local-factor.native-cadical-result.v1"
   and result["attempt_id"]==terminal["attempt_id"]==FIXED["solver"]
   and result["status"]=="COMPUTATIONAL_RESTRICTED_UNSAT_UNCERTIFIED_NO_CANDIDATE"
   and result["solver_status"]=="UNSAT" and result["solver_calls"]==1
   and result["solver_process_spawned"] is True,"original single-call UNSAT status")
  need(all(result[key]==0 for key in ("decoder_calls","map_checker_calls","original_map_calls","renderer_calls","encoder_calls","native_proof_calls"))
   and result["formal_Lean_acceptance"] is False and result["formal_witness_available"] is False
   and result["formal_exclusion"] is False and result["proof_certificate"] is None
   and result["candidate_status"]=="ABSENT","original noncandidate status preserved")
  need(terminal["schema"]=="p196.local-factor.original-process-terminal.v1"
   and terminal["stage"]=="SOLVER" and terminal["status"]=="PROCESS_TERMINATED"
   and terminal["process_spawned"] is True and terminal["exit_code"]==20
   and terminal["error"] is None and terminal["automatic_retry"] is False,"original solver terminal")
  need(result["solver_terminal"]==terminal and result["output_manifest_pin"]==actual["manifest"]
   and result["processes"]==[{"stage":"SOLVER","terminal":actual["terminal"],"exit_code":20,"status":"PROCESS_TERMINATED"}],"original result/terminal/manifest joins")
  need(actual["stdout"]==FIXED["stdout_pin"]==terminal["stdout"]==manifest_map["solver.stdout"]
   and actual["stderr"]==terminal["stderr"]==manifest_map["solver.stderr"]
   and actual["terminal"]==manifest_map["SOLVER_TERMINAL.json"],"exact original stream pins")
  need(manifest_map["BUDGET_BEFORE.json"]==c["budget_before"],"same original solver budget member")
  budget_member=prefix+"BUDGET_BEFORE.json"
  need(member_bytes(z,by_name[budget_member],c["budget_before"],True)==(controls/"BUDGET_BEFORE.json").read_bytes(),"unchanged whole original solver ledger")
  original_out=out/"original";original_out.mkdir(exist_ok=False)
  for role,data in selected.items():save_raw(original_out/FILES[role],data)
  exact_members={FILES[role]:{"member":prefix+FILES[role],"pin":actual[role]} for role in FILES}
  report={"schema":"p196.local-factor.original-stdout-inspection.v1",
   "status":"EXACT_ORIGINAL_ARCHIVE_ALL_MEMBER_HASHES_AND_STDOUT_RECOVERED_DATA_ONLY","attempt_id":FIXED["attempt"],
   "solver_attempt_id":FIXED["solver"],"run_id":original["run_id"],"head_sha":original["head_sha"],
   "artifact_id":artifact_spec["id"],"artifact":artifact_spec,"archive_pin":archive_pin,
   "artifact_metadata_pin":pin(artifact_raw),"artifact_list_response_pin":original["artifact_list_response_pin"],
   "artifact_list_response_origin":"connector fetch_workflow_run_artifacts; exact preserved original response",
   "run_metadata_pin":pin(run_raw),"expired":False,"expires_at":artifact["expires_at"],
   "actual_original_member_prefix":prefix,"manifest_member":mi.filename,"manifest_pin":actual["manifest"],
   "inventory":inventory,"exact_members":exact_members,"original_receipt_pins":actual,
   "original_json_and_stream_copies":{role:"outputs/original/"+FILES[role] for role in FILES},
   "original_result_status":result["status"],"original_solver_exit_code":20,"original_solver_calls":1,
   "original_candidate_status":result["candidate_status"],"original_formal_exclusion":False,
   "auxiliary_original_budget":{"member":budget_member,"pin":c["budget_before"]},
   "original_intake":c["original_intake"],"control_pin":pin(raw),"reader_pin":c["reader_pin"],
   "source_peer":c["source_peer"],"entry_pin":pin(entry_raw),"inspection_run_id":entry["run_id"],"inspection_head":entry["head"],
   "archive_download_attempts":1,"new_encoder_calls":0,"new_solver_calls":0,"new_map_calls":0,
   "new_renderer_calls":0,"new_native_calls":0,"runtime_or_provider_calls":0,
   "separate_runtime_or_provider_downloads":0,"archive_members_executed":0,"executable_members_extracted":0,
   "original_receipt_and_stream_members_copied":5,"original_bytes_copied_without_rewriting":True,
   "all_zip_entries_enumerated":True,"all_regular_zip_members_stream_hashed":True,
   "full_archive_Git_size_SHA256":True,"selected_member_count":5,"manifest_output_count":len(manifest_map),
   "budget_policy":policy}
  report_pin=save_json(out/"INSPECTION.json",report)
  need(report_pin["bytes"]<=LIMITS["report_bytes"],"full report exceeds held console envelope; artifact retains full bytes")
  state.update(status=report["status"],stage="complete",report_pin=report_pin,
   selected_member_count=5,inventory_member_count=len(inventory))
  print(json.dumps({"record":"P196_FACTOR32_STDOUT_RECOVERY_COMPLETE","status":state["status"],"report_pin":report_pin,
   "selected_member_count":5,"inventory_member_count":len(inventory),"new_solver_calls":0},sort_keys=True),flush=True)

def main():
 ap=argparse.ArgumentParser();ap.add_argument("--root",required=True);args=ap.parse_args()
 root=Path(args.root).resolve()
 need(root==Path(os.environ["RUNNER_TEMP"]).resolve()/FIXED["root"],"exact data-only root")
 need(root.is_dir() and (root/"outputs").is_dir(),"workflow-bound root")
 started=time.monotonic()
 state={"schema":"p196.local-factor.inspection-result.v1","attempt_id":FIXED["attempt"],
  "status":"INSPECTION_STARTED_DATA_ONLY","stage":"held source binding","archive_download_attempts":0,
  "started_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"new_solver_calls":0,
  "new_encoder_calls":0,"new_map_calls":0,"new_renderer_calls":0,"new_native_calls":0}
 code=2
 try:
  inspect(root,state);code=0
 except BaseException as error:
  state.update(status="INSPECTION_FAILED_NO_PROJECT_EXECUTION",error_type=type(error).__name__)
  print("DATA_ONLY_INSPECTION_FAILED:"+type(error).__name__,file=sys.stderr,flush=True)
 finally:
  state["wall_seconds"]=time.monotonic()-started;state["ended_utc"]=datetime.datetime.now(datetime.timezone.utc).isoformat()
  save_json(root/"outputs/INSPECTION_RESULT.json",state)
 return code

if __name__=="__main__":raise SystemExit(main())
