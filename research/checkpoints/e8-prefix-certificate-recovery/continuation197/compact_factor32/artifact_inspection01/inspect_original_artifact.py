#!/usr/bin/env python3
"""Read one exact original Factor32 ZIP; execute no archived file or project code."""
from pathlib import Path
import argparse, datetime, hashlib, json, os, re, stat, sys, time, urllib.error, urllib.parse, urllib.request, zipfile

FIXED=json.loads(r'''{"repository":"taco-jpg/p196-algorithm","attempt":"r32-u0-t240-terminal12-family-artifact-inspection-original01","generation":"r32-u0-t240-terminal12-family-local-factor-inputs-original01","root":"p196-factor32-original-artifact-inspection01","ref":"refs/heads/ci/root197-factor32-artifact-inspection01","packet":"research/checkpoints/e8-prefix-certificate-recovery/continuation197/compact_factor32/artifact_inspection01/","workflow":".github/workflows/root197-factor32-artifact-inspection01.yml","preparation_message":"research(root197): prepare factor32 original artifact inspection01","activation_message":"ci(root197): inspect factor32 original artifact data only01","output_artifact_prefix":"root197-factor32-artifact-inspection"}''')
ROLES=json.loads(r'''{"encoder":{"name":"local_factor_cnf.cjs","path":"inputs/local_factor_cnf.cjs","static_pin":{"git_blob":"29d6eed0150d687e2a05c0031798ee50e737d0b6","bytes":11072,"sha256":"40714144bcea78f56c7c5444e48fc4ba15d16186d59364e51fd0f69e9d7265c5"}},"validator":{"name":"local_factor_validate.py","path":"inputs/local_factor_validate.py","static_pin":{"git_blob":"1fb1e8cd6454e6b00f1c52e57c75a07c77edf35b","bytes":30376,"sha256":"6600b1199add117d13d71a41653bbdc7a64175af0986aace9ee5f6c552258e02"}},"map_checker":{"name":"local_factor_original_map_check.cjs","path":"inputs/local_factor_original_map_check.cjs","static_pin":{"git_blob":"ce2e80d7f3e346e62d25a48f1d36045ddf2bf34a","bytes":5180,"sha256":"b5b695e899e68964834a2177af3bed403fc4e98cd33c4b691dab0d3c12599e7d"}},"renderer":{"name":"local_factor_certificate.py","path":"inputs/local_factor_certificate.py","static_pin":{"git_blob":"4570613d1c6c594098052ddf7ea68889c77b70a4","bytes":14944,"sha256":"3e48bbb85f014cd062ee55bcc90734671f1d504b08d0aa03bf6e9a2b5738173b"}},"config":{"name":"CONFIG.json","path":"inputs/CONFIG.json","static_pin":{"git_blob":"e0304e9ea6d54e5c66b8f545cc46a656735257cf","bytes":420,"sha256":"f8060515a730d335610d35f27e2edbdd4e4f569f9917fbc7fb887a816303932f"}},"scope":{"name":"SCOPE.json","path":"inputs/SCOPE.json","static_pin":{"git_blob":"e30d2f8f43db1837599df1e48be3ba0196ab3387","bytes":35125,"sha256":"60885db9047c315c7f08446d67c9f8330f1102eb1354657416a52c5549d6e596"}},"source_author":{"name":"SOURCE_AUTHOR.json","path":"inputs/SOURCE_AUTHOR.json","static_pin":{"git_blob":"f9ea5fed3e5559d71aa4534adbd361d8d4298644","bytes":278211,"sha256":"355553cd4da0479e2d7ed47882057f3cbf3d7e67f3be4d45132aad49f942c27b"}},"contract_template":{"name":"CONTRACT_TEMPLATE.json","path":"inputs/CONTRACT_TEMPLATE.json","static_pin":{"git_blob":"1f6fde3400213882fb260e638832e5ea57007883","bytes":7638,"sha256":"797344ce72529ab58c96d8b7960be3fcaa34760d8cafab40e63d7f3f350ddd0d"}},"recurrence_receipt":{"name":"RECURRENCE115_RECEIPT.json","path":"inputs/RECURRENCE115_RECEIPT.json","static_pin":{"git_blob":"de2217a96873cdcf8bd6fd8a9851a219d3c508c7","bytes":34976,"sha256":"c4dd2cccd88fbae35e32d37f4d01d54726a9a8ac8b5974c6548d686ac6909bd4"}},"registry":{"name":"REGISTRY115.json","path":"inputs/REGISTRY115.json","static_pin":{"git_blob":"7e31a29a329778d193a6198cf2704e63a601f4a6","bytes":13835,"sha256":"59848c8b12bf9e264949071754ba9935413c910d51b2b6847a131d46be41d025"}},"cnf":{"name":"INPUT.cnf","path":"outputs/data/INPUT.cnf","static_pin":null},"encoding":{"name":"ENCODING.json","path":"outputs/data/ENCODING.json","static_pin":null},"readback":{"name":"READBACK.json","path":"outputs/READBACK.json","static_pin":null},"preparation":{"name":"PREPARATION.json","path":"outputs/PREPARATION.json","static_pin":null},"data_custody":{"name":"DATA_CUSTODY.json","path":"outputs/DATA_CUSTODY.json","static_pin":null},"encoder_result":{"name":"ENCODER_RESULT.json","path":"outputs/data/RESULT.json","static_pin":null},"generation_result":{"name":"GENERATION_RESULT.json","path":"outputs/RESULT.json","static_pin":null},"qualified_contract":{"name":"QUALIFIED_CONTRACT.json","path":"QUALIFIED_CONTRACT.json","static_pin":null},"generation_control":{"name":"GENERATION_CONTROL.json","path":"CONTROL.json","static_pin":null},"generation_peer":{"name":"GENERATION_PEER.json","path":"SOURCE_PEER.json","static_pin":null},"generation_runtime":{"name":"GENERATION_RUNTIME.json","path":"RUNTIME.json","static_pin":null},"generation_manifest":{"name":"GENERATION_OUTPUT_MANIFEST.json","path":"outputs/OUTPUT_MANIFEST.json","static_pin":null},"node_binary":{"name":"node.original","path":"runtime/node.original","static_pin":null},"python_binary":{"name":"python.original","path":"runtime/python.original","static_pin":null}}''')
STATIC_INPUTS={role:{"name":row["name"],"pin":row["static_pin"]} for role,row in ROLES.items() if row["static_pin"] is not None}
RECEIPTS=json.loads(r'''["preparation","readback","data_custody","encoder_result","generation_result","qualified_contract","generation_control","generation_peer","generation_runtime","generation_manifest"]''')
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
 actual={"git_blob":h1.hexdigest(),"bytes":total,"sha256":h256.hexdigest()}
 need(wanted is None or actual==wanted,"member whole Git/size/SHA256")
 return b"".join(parts) if collect else actual

def inspect(root,state):
 controls=root/"controls";out=root/"outputs"
 raw=(controls/"CONTROL.json").read_bytes();c=json.loads(raw)
 need(c["schema"]=="p196.local-factor.artifact-inspection-control.v1"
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
 auth=c["authorization"];original=c["original_generation"];policy=c["budget_policy"]
 need(valid_pin(original["artifact_list_response_pin"])
  and pin((controls/"ARTIFACT_LIST_RESPONSE.json").read_bytes())==original["artifact_list_response_pin"],"preserved connector artifact-list provenance")
 need(c["generated_counts"] is None and c["actual_member_names"] is None,"no speculative control counts or member names")
 need(auth["schema"]=="p196.local-factor.data-inspection-authorization.v1"
  and auth["status"]=="AUTHORIZED_ONE_ORIGINAL_ARTIFACT_READ" and auth["owner"]=="/root","Root grant")
 need(isinstance(auth["grant_ref"],str) and auth["grant_ref"].strip()
  and auth["attempt_id"]==FIXED["attempt"] and auth["call_limits"]==CALLS,"one data-only grant")
 need(auth["original_artifact_id"]==original["artifact"]["id"]
  and auth["original_run_id"]==original["run_id"] and auth["original_head"]==original["head_sha"]
  and auth["original_intake"]==c["original_intake"] and auth["source_peer"]==c["source_peer"],"grant evidence")
 need(original["repository"]==FIXED["repository"] and original["generation_attempt_id"]==FIXED["generation"]
  and original["run_attempt"]==1 and type(original["run_id"]) is int and original["run_id"]>0
  and original["run_id"]!=entry["run_id"] and type(original["repository_id"]) is int
  and re.fullmatch(r"[0-9a-f]{40}",original["head_sha"] or "") is not None,"original generation identity")
 need(isinstance(original["head_branch"],str) and original["head_branch"],"original branch")
 need(set(original["receipt_pins"])==set(RECEIPTS) and all(x is None or valid_pin(x) for x in original["receipt_pins"].values()),"optional exact original receipt pins")
 artifact_spec=original["artifact"];archive_want=artifact_spec["archive_pin"]
 need(type(artifact_spec["id"]) is int and artifact_spec["id"]>0
  and artifact_spec["name"]=="root197-factor32-inputs-"+str(original["run_id"])+"-attempt-1","exact final generation artifact")
 need(set(archive_want)=={"bytes","sha256"} and type(archive_want["bytes"]) is int
  and 0<archive_want["bytes"]<=LIMITS["archive_bytes"]
  and re.fullmatch(r"[0-9a-f]{64}",archive_want["sha256"] or "") is not None,"actual archive pin")
 budget=json.loads((controls/"BUDGET_BEFORE.json").read_bytes())
 need(budget["original_seconds"]==19800 and budget["reserved_unmeasured_seconds"]==1281
  and budget["active_original_reservations"]==[],"unchanged original generation budget")
 need(policy["status"]=="PRESERVE_SETTLED_ORIGINAL_ALLOWANCE_NO_RESET"
  and policy["original_seconds"]==19800 and policy["reserved_unmeasured_seconds"]==1281
  and valid_pin(policy["original_generation_control"])
  and policy["original_generation_budget"]==c["budget_before"],"same original hold")
 need(type(policy["original_reserved_seconds"]) is int and policy["original_reserved_seconds"]==budget["next_remaining_seconds"]
  and type(policy["generation_charge_seconds"]) is int and policy["generation_charge_seconds"]>0
  and type(policy["intervening_original_debit_seconds"]) is int and policy["intervening_original_debit_seconds"]>=0
  and policy["remaining_before_inspection_seconds"]==policy["original_reserved_seconds"]-policy["generation_charge_seconds"]-policy["intervening_original_debit_seconds"]
  and policy["remaining_before_inspection_seconds"]>=1201,"actual settled debit and held inspection ceiling")
 need(policy["job_ceiling_seconds"]=={"original":600,"cleanup":600,"timestamp_allowance":1,"sum_without_queue_gaps":1201}
  and policy["queue_gaps_are_bounded"] is False and policy["available_for_other_native_entries"]==0
  and policy["fresh_budget_created"] is False,"no budget reset")
 current_raw=(controls/"CURRENT_BUDGET.json").read_bytes();current=json.loads(current_raw)
 need(valid_pin(policy["current_budget_before"]) and pin(current_raw)==policy["current_budget_before"],"exact current original ledger")
 need(current["original_seconds"]==19800 and current["reserved_unmeasured_seconds"]==1281
  and current["active_original_reservations"]==[] and policy["generation_charge_already_settled"] is True
  and current["next_remaining_seconds"]==policy["remaining_before_inspection_seconds"]==policy["reserved_seconds"],"settled generation debit is not charged twice")
 state["stage"]="original API identity"
 with (root/"ARCHIVE_READ_LATCH.json").open("x",encoding="utf-8") as handle:
  json.dump({"attempt_id":FIXED["attempt"],"artifact_id":artifact_spec["id"],"maximum_archive_downloads":1,"automatic_retry":False},handle,sort_keys=True)
 opener=urllib.request.build_opener(NoRedirect());token=os.environ["GH_TOKEN"]
 run,run_raw=api_json(opener,FIXED["repository"],token,"actions/runs/"+str(original["run_id"]))
 save_raw(out/"ORIGINAL_RUN_METADATA.json",run_raw)
 need(run["id"]==original["run_id"] and run["run_attempt"]==1 and run["head_sha"]==original["head_sha"]
  and run["head_branch"]==original["head_branch"] and run["status"]=="completed" and run["conclusion"]=="success"
  and run["repository"]["id"]==original["repository_id"] and run["repository"]["full_name"]==FIXED["repository"],"actual generation run")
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
  save_json(out/"ZIP_INVENTORY.json",inventory)
  by_name={x.filename:x for x in infos};manifest_rel=ROLES["generation_manifest"]["path"]
  candidates=[x for x in infos if not x.is_dir() and x.filename.endswith(manifest_rel)
   and (x.filename[:-len(manifest_rel)]=="" or x.filename[:-len(manifest_rel)].endswith("/"))]
  need(len(candidates)==1,"unique actual manifest suffix")
  mi=candidates[0];manifest_raw=member_bytes(z,mi,original["receipt_pins"]["generation_manifest"],True)
  manifest=json.loads(manifest_raw);prefix=mi.filename[:-len(manifest_rel)]
  need(manifest["schema"]=="p196.local-factor.original-output-manifest.v1"
   and manifest["status"]=="COMPLETE_ORIGINAL_FILES" and manifest["solver_calls"]==0
   and manifest["native_proof_calls"]==0 and isinstance(manifest["files"],list),"original complete manifest")
  manifest_map={}
  for item in manifest["files"]:
   path=item["path"]
   need(safe_path(path) and path not in manifest_map and valid_pin(item["pin"]),"unique original manifest record")
   need(prefix+path in by_name and not by_name[prefix+path].is_dir(),"original manifest actual ZIP member")
   manifest_map[path]=item["pin"]
  need(manifest_rel not in manifest_map,"original manifest excludes itself")
  receipt_raws={"generation_manifest":manifest_raw};values={"generation_manifest":manifest}
  rp={"generation_manifest":pin(manifest_raw)}
  state["stage"]="whole original receipts"
  for role in RECEIPTS:
   if role=="generation_manifest":continue
   rel=ROLES[role]["path"];want=manifest_map.get(rel)
   need(valid_pin(want),"original receipt manifest join "+role)
   supplied=original["receipt_pins"][role]
   need(supplied is None or supplied==want,"optional original receipt pin "+role)
   rp[role]=want
   data=member_bytes(z,by_name[prefix+rel],want,True)
   receipt_raws[role]=data;values[role]=json.loads(data)
  p=values["preparation"];r=values["readback"];e=values["encoder_result"];result=values["generation_result"]
  runtime=values["generation_runtime"];gc=values["generation_control"];qualified=values["qualified_contract"]
  need(p["schema"]=="p196.local-factor.preparation.v1" and p["status"]=="PREPARED_EXACT_LOCAL_FACTOR_INPUTS_NO_SOLVER"
   and result["status"]==p["status"] and p["generation_attempt_id"]==result["generation_attempt_id"]==FIXED["generation"],"original prepared status")
  need(r["schema"]=="p196.local-factor.readback.v1" and r["status"]=="EXACT_ORIGINAL_STEP_FULL_PROFILE_CNF"
   and r["attempt_id"]==e["attempt_id"]==FIXED["generation"],"original independent readback")
  need(p["input_files"]==r["files"]==e["files"]==result["input_files"]
   and p["counts"]==r["counts"]==e["counts"]==result["counts"],"whole original data/count joins")
  need(p["readback"]==result["readback"]==rp["readback"] and p["original_encoder_result"]==rp["encoder_result"]
   and result["preparation"]==rp["preparation"],"original result joins")
  need(p["qualified_contract"]==r["contract"]==rp["qualified_contract"] and p["control"]==rp["generation_control"]
   and p["source_peer"]==rp["generation_peer"] and p["runtime"]==rp["generation_runtime"]
   and p["custody"]==result["custody"]==rp["data_custody"],"original custody/source joins")
  need(p["source_files"]==gc["inputs"]==STATIC_INPUTS and gc["generation_attempt_id"]==FIXED["generation"]
   and gc["status"]=="FROZEN_EXACT_FACTOR32_INPUT_GENERATION","same fixed Factor32 application")
  need(rp["generation_control"]==policy["original_generation_control"]
   and gc["reserved_seconds"]==policy["original_reserved_seconds"] and gc["budget_before"]==p["budget_before"]==c["budget_before"]
   and gc["source_peer"]==rp["generation_peer"],"same original generation allowance")
  need(qualified["binding"]["input_control"]==rp["generation_control"]
   and qualified["binding"]["source_peer"]==rp["generation_peer"],"immutable qualified source contract")
  need(runtime["schema"]=="p196.local-factor.runtime-custody.v1" and runtime["binary_copies_full_readback"] is True
   and runtime["runtime_downloads"]==runtime["provider_downloads"]==runtime["provider_calls"]==0,"original runtime bytes only")
  budget_member=prefix+"BUDGET_BEFORE.json"
  need(manifest_map.get("BUDGET_BEFORE.json")==c["budget_before"],"original budget manifest join")
  budget_raw=member_bytes(z,by_name[budget_member],c["budget_before"],True)
  need(budget_raw==(controls/"BUDGET_BEFORE.json").read_bytes(),"whole unchanged original ledger")
  expected=dict(rp)
  expected.update({role:row["static_pin"] for role,row in ROLES.items() if row["static_pin"] is not None})
  expected["cnf"]=p["input_files"]["cnf"];expected["encoding"]=p["input_files"]["encoding"]
  expected["node_binary"]=runtime["node"]["pin"];expected["python_binary"]=runtime["python"]["pin"]
  need(set(expected)==set(ROLES) and len(expected)==24 and all(valid_pin(x) for x in expected.values()),"all24 actual pins")
  need(p["input_files"]["config"]==ROLES["config"]["static_pin"],"original fixed configuration")
  state["stage"]="stream hash all24 actual requested members";exact_members={}
  for role,row in ROLES.items():
   member=prefix+row["path"];want=expected[role]
   if role!="generation_manifest":need(manifest_map.get(row["path"])==want,"selected manifest join "+role)
   if role not in RECEIPTS:member_bytes(z,by_name[member],want)
   exact_members[row["name"]]={"member":member,"pin":want}
  need(len({x["member"] for x in exact_members.values()})==24,"all24 distinct actual members")
  original_out=out/"original";original_out.mkdir(exist_ok=False)
  for role,data in receipt_raws.items():save_raw(original_out/ROLES[role]["name"],data)
  report={"schema":"p196.local-factor.original-artifact-inspection.v1",
   "status":"EXACT_ORIGINAL_ZIP_AND_24_MEMBERS_VERIFIED_DATA_ONLY","attempt_id":FIXED["attempt"],
   "generation_attempt_id":FIXED["generation"],"run_id":original["run_id"],"head_sha":original["head_sha"],
   "artifact_id":artifact_spec["id"],"artifact":artifact_spec,"archive_pin":archive_pin,
   "artifact_metadata_pin":pin(artifact_raw),"artifact_list_response_pin":original["artifact_list_response_pin"],
   "artifact_list_response_origin":"connector fetch_workflow_run_artifacts; exact preserved original response",
   "run_metadata_pin":pin(run_raw),"expired":False,"expires_at":artifact["expires_at"],
   "actual_generated_root_prefix":prefix,"manifest_member":mi.filename,"manifest_pin":rp["generation_manifest"],
   "inventory":inventory,"exact_members":exact_members,"input_pins":expected,"counts":p["counts"],
   "receipt_pins":rp,"original_json_copies":{role:"outputs/original/"+ROLES[role]["name"] for role in RECEIPTS},
   "auxiliary_original_budget":{"member":budget_member,"pin":c["budget_before"]},
   "original_intake":c["original_intake"],"control_pin":pin(raw),"reader_pin":c["reader_pin"],
   "source_peer":c["source_peer"],"entry_pin":pin(entry_raw),"inspection_run_id":entry["run_id"],"inspection_head":entry["head"],
   "archive_download_attempts":1,"new_encoder_calls":0,"new_solver_calls":0,"new_map_calls":0,
   "new_renderer_calls":0,"new_native_calls":0,"runtime_or_provider_calls":0,
   "separate_runtime_or_provider_downloads":0,"archive_members_executed":0,"executable_members_extracted":0,"original_receipt_members_copied":10,
   "receipt_bytes_copied_without_rewriting":True,"all_zip_entries_enumerated":True,
   "all24_requested_member_bytes_hashed":True,"auxiliary_payloads_read":["BUDGET_BEFORE.json"],
   "budget_policy":policy}
  report_pin=save_json(out/"INSPECTION.json",report)
  need(report_pin["bytes"]<=LIMITS["report_bytes"],"full report exceeds held console envelope; artifact retains full bytes")
  state.update(status="EXACT_ORIGINAL_ZIP_AND_24_MEMBERS_VERIFIED_DATA_ONLY",stage="complete",
   report_pin=report_pin,selected_member_count=24,inventory_member_count=len(inventory))
  print(json.dumps({"record":"P196_FACTOR32_INSPECTION_COMPLETE","status":state["status"],"report_pin":report_pin,
   "selected_member_count":24,"inventory_member_count":len(inventory),"new_solver_calls":0},sort_keys=True),flush=True)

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
