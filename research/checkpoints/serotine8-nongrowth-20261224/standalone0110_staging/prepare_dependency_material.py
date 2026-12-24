#!/usr/bin/env python3
"""Package exact already-accepted dependency material. No native proof processes."""
import argparse,hashlib,io,json,gzip,tarfile,zipfile,importlib.util,sys
from pathlib import Path
sys.dont_write_bytecode=True
def ident(b):return {"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
def gitblob(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def save(p,x):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,sort_keys=True,indent=2)+"\n")
def write(p,b):p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
def exact(b,p):assert ident(b)=={k:p[k] for k in ("sha256","bytes")},p
def pack(path,entries):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("wb") as raw:
      with gzip.GzipFile(filename="",mode="wb",compresslevel=9,mtime=0,fileobj=raw) as gz:
       with tarfile.open(fileobj=gz,mode="w|",format=tarfile.USTAR_FORMAT) as tar:
        for name,data in sorted(entries.items()):
         item=tarfile.TarInfo(name);item.size=len(data);item.mtime=0;item.uid=item.gid=0
         item.uname=item.gname="";item.mode=0o644;item.type=tarfile.REGTYPE;tar.addfile(item,io.BytesIO(data))
    raw=path.read_bytes();return {**ident(raw),"git_blob":gitblob(raw)}
def main():
 p=argparse.ArgumentParser();p.add_argument("--root",type=Path,required=True);a=p.parse_args()
 repo=a.root;cp=repo/"research/checkpoints/serotine8-nongrowth-20261224";st=cp/"standalone0110_staging"
 packet=st/"packet";inp=st/"originals/n152_input"
 spec=importlib.util.spec_from_file_location("original_lean_policy",inp/"lean_source.py");policy=importlib.util.module_from_spec(spec);spec.loader.exec_module(policy)
 for name in ["successor_gate.py","lean_source.py","consumer_runtime_hydrate.py"]:
  write(packet/"helpers"/name,(inp/name).read_bytes())
 outer_raw=(cp/"accepted32/accepted_import_cache_manifest.json").read_bytes()
 assert hashlib.sha256(outer_raw).hexdigest()=="f3c591572c38cccbf0c1c9b920f1a609a2421081bb279bf67e712e1f77661dd5"
 outer=json.loads(outer_raw);assert outer["module_count"]==74 and outer["accepted_module_count"]==32
 bindings=[];checks=[];all_archives=[]
 with zipfile.ZipFile(st/"originals/accepted32_artifact.zip") as z:
  entries={}
  for row in outer["archive_members"]:
   raw=z.read("nongrowth-import-closure/"+row["path"]);exact(raw,row);entries[row["path"]]=raw
  assert len(entries)==596
  report=json.loads(entries["evidence/canonical_verification.json"])
  assert report["status"]=="passed" and report["errors"]==[]
  assert report["source_commit"]=="6e38dbf7bd87f15b7265e1ecfb9ee654c2064241"
  accepted=report["phases"]["kernel_replay"]["accepted_module_keys"]
  for row in outer["modules"]:
   module=row["module"];fs=row["files"];data={k:entries[fs[k]["path"]] for k in ["source","object","trace"]}
   assert report["source_modules_sha256"][module]==ident(data["source"])["sha256"]==row["source_sha256"]
   key=hashlib.sha256(report["toolchain"].strip().encode()+data["object"]+data["trace"]).hexdigest()
   assert key==row["computed_object_trace_key"]
   official=accepted.get(module) if row["root"] else None
   if row["root"]:assert official==key
   imports=policy.imports(data["source"].decode())
   b={"module":module,"origin":"accepted32_original74","status":row["status"],"credit":row["credit"],
      "source_git_blob":gitblob(data["source"]),"imports":row["imports"],"external_imports":row["external_imports"],
      "all_imports":imports,"computed_original_object_trace_key":key,"original_official_accepted_key":official}
   for kind in ["source","object","trace"]:
    b.update({kind+"_path":"accepted_imports/gate32/"+fs[kind]["path"],
              kind+"_sha256":fs[kind]["sha256"],kind+"_bytes":fs[kind]["bytes"]})
   bindings.append(b)
   source=repo/fs["source"]["path"]
   if source.exists():assert source.read_bytes()==data["source"],"Existing canonical source mismatch: "+module
   else:write(source,data["source"])
  archive=st/"accepted32_original_import_cache.tar.gz";pin=pack(archive,entries)
  assert pin=={"sha256":"404c529f0bf498f50426d5d2244b86f7a99080e37ecd0beb89f56711539ff4e1","bytes":21860805,"git_blob":"e2b70802f6bb6ea54308fd4029a942734fcff08e"}
  write(packet/"manifests/accepted32_archive_manifest.json",outer_raw)
  all_archives.append({"kind":"accepted32","manifest_path":"manifests/accepted32_archive_manifest.json",
    "destination":"accepted_imports/gate32","pin":pin,"original_receipt_commit":"e144857128c6b80a8397a1f5db9b47eec180bb42",
    "remote_path":"reports/research/Direct196NongrowthOverflow/accepted_import_cache.tar.gz"})
  checks.append({"scope":"original32","archive_members":596,"original_module_pairs":74,"official_selected_keys":32,
    "sha256":pin["sha256"],"reconstructed_container_matches_original_git_blob":True})
 control=json.loads((inp/"control.json").read_text())
 for name,pin in control["files"].items():
  file=inp/name
  if file.exists():exact(file.read_bytes(),pin)
 expected_blobs={"CarrySeparation":"f575da48661c99f11cfbee5e451e1c65b8afb9e5","TraceExit":"59bff92fbd41545875811495f210beed7c947815","NeutralRunInverse":"9394114b2aa52e7be3defef1d190c6ed8853aa99"}
 n152={}
 with zipfile.ZipFile(st/"originals/n152_artifact.zip") as z:
  result_raw=z.read("r73-run/result.json");result=json.loads(result_raw)
  assert ident(result_raw)=={"bytes":9180,"sha256":"4d2e8536ad5532359b523241c1574a10dd9975503c5bd3bb2ac42e917f51f965"}
  assert result["status"]=="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS" and result["native_processes"]==6
  assert z.read("r73-run/evidence/control.json")==(inp/"control.json").read_bytes()
  for n in z.namelist():
   if n.startswith("r73-run/evidence/") or n in ["r73-run/result.json","r73-run/ImportedAudit.lean","r73-runtime-receipt.json"]:
    n152["original73/"+n]=z.read(n)
  for basename,gitpin in expected_blobs.items():
   module="P196.N152CarrySeparation."+basename;path=module.replace(".","/");source=z.read("r73-run/work/"+path+".lean")
   obj=z.read("r73-run/work/"+path+".olean");pin=control["dependencies"][module]
   assert ident(source)["sha256"]==pin["source_sha256"] and ident(obj)["sha256"]==pin["object_sha256"]
   assert gitblob(source)==gitpin
   rr=json.loads(z.read("r73-run/evidence/dependency_replay_"+basename+".json"))
   assert rr["status"]=="PASS" and rr["exit_code"]==0
   assert rr["source_sha256"]==pin["source_sha256"] and rr["input_object_sha256"]==rr["object_sha256"]==pin["object_sha256"]
   assert rr["command"][-2:]==["-v",module] and rr["command"][0].endswith("/lean4checker")
   assert ident(z.read("r73-run/evidence/dependency_replay_"+basename+".log"))["sha256"]==rr["log_sha256"]
   n152["sources/"+path+".lean"]=source;n152["lib/"+path+".olean"]=obj
   imports=policy.imports(source.decode())
   bindings.append({"module":module,"origin":"original73_standalone","status":"original_official_same_object_replay_bound",
     "credit":"Original compiled object and official replay retained; no new old-module replay",
     "source_path":"accepted_imports/n152/sources/"+path+".lean","source_sha256":ident(source)["sha256"],"source_bytes":len(source),
     "source_git_blob":gitblob(source),"object_path":"accepted_imports/n152/lib/"+path+".olean",
     "object_sha256":ident(obj)["sha256"],"object_bytes":len(obj),"trace_path":None,"trace_sha256":None,
     "all_imports":imports,"imports":[x for x in imports if x.startswith("P196.")],"external_imports":[x for x in imports if not x.startswith("P196.")],
     "original_official_accepted_key":None,"original_official_replay_receipt_sha256":ident(z.read("r73-run/evidence/dependency_replay_"+basename+".json"))["sha256"],
     "original_run":51657819813,"original_artifact":17797422011,"legacy_compile_warning_as_error_claim":False})
 for file in inp.rglob("*"):
  if file.is_file():n152["original_input/"+file.relative_to(inp).as_posix()]=file.read_bytes()
 n152["original_input/parts/part-000.b64"]=(st/"originals/n152_part0.b64").read_bytes()
 for file in (st/"originals/published73").glob("*"):
  if file.is_file():n152["published73/"+file.name]=file.read_bytes()
 n152["intake/original_n152_intake.json"]=(cp/"intake/n152_neutral_inverse/intake.json").read_bytes()
 n152_info={"schema":"original-n152-three-dependency-bundle-v1","scope":"Three exact original modules; no new mathematical credit",
   "original_artifact":{"id":17797422011,"bytes":6286514,"sha256":"baca36d885565d220c495e6dbd4fe2d298269d6f386bdcfd770a528f485092cf"},
   "original_source_commit":"7da9bc79cb5cb8ab0d8fcce8e56ef1a5e67f0cf4","original_run":51657819813,
   "source_reference_commit":"4caa062d52dbbd45ddbb2d5ce3d6644f5f04a4e1",
   "module_bindings":[b for b in bindings if b["origin"]=="original73_standalone"],
   "qualification":"Legacy compile logs include three unused-variable warnings; no strict-warning-as-error claim for legacy compilation. Original73 official same-object replays succeeded. No synthetic trace or canonical accepted key.",
   "native_processes_this_intake":0}
 n152["bundle_manifest.json"]=(json.dumps(n152_info,sort_keys=True,indent=2)+"\n").encode()
 n152pin=pack(packet/"bundles/n152_original_dependency_bundle.tar.gz",n152)
 n152manifest={**n152_info,"archive":n152pin,"files":{"n152_original_dependency_bundle.tar.gz":n152pin},
   "archive_members":[{"path":n,**ident(b)} for n,b in sorted(n152.items())]}
 save(packet/"manifests/n152_bundle_manifest.json",n152manifest)
 all_archives.append({"kind":"original73","archive_path":"bundles/n152_original_dependency_bundle.tar.gz",
   "manifest_path":"manifests/n152_bundle_manifest.json","destination":"accepted_imports/n152","pin":n152pin})
 checks.append({"scope":"original73","module_pairs":3,"official_same_object_receipts":3,"synthetic_traces":0,"archive":n152pin})
 ap={};module="P196.Agent104P620Witness.ActualPrefix";base="lean/"+module.replace(".","/")
 expected={"source":("lean","12ab93f4075277e7ea53eb989d44d28450755d4533a6a071bed87926ca552df5",12661),
  "object":("olean","9c5fe30a4f93795dd654a0b8366a608b588fb007d7d984142d85902dd855de16",976840),
  "trace":("trace","a438edd15ea72b919e9736a139596d12724540ddcf0db9ef146010c66d750756",1804)}
 with zipfile.ZipFile(st/"originals/actualprefix_artifact.zip") as z:
  for suffix,sha,size in expected.values():
   raw=z.read(base+"."+suffix);assert ident(raw)=={"sha256":sha,"bytes":size};ap[base+"."+suffix]=raw
  ledger=json.loads(z.read("kernel-replay-ok.json"));key=hashlib.sha256(control["toolchain"].strip().encode()+ap[base+".olean"]+ap[base+".trace"]).hexdigest()
  assert key==ledger[module]=="15cfa04cfca3476560ca27eadfd768f5369f3cd37ad817aca7f2e50d2fa6654e"
  carrier=json.loads(z.read("verification.json"));assert carrier["status"]=="passed" and carrier["errors"]==[]
  assert carrier["source_modules_sha256"][module]==expected["source"][1]
  for n in ["kernel-replay-ok.json","verification.json","manifest.json","native_replay_ledger_binding.json"]:ap["originalA6/"+n]=z.read(n)
  for oldmodule in ["P196.Foundations.LychrelDigitSums","P196.Agent104P620Witness.PrefixInverse"]:
   row=next(b for b in bindings if b["module"]==oldmodule)
   for kind,suffix in [("source","lean"),("object","olean"),("trace","trace")]:
    assert ident(z.read("lean/"+oldmodule.replace(".","/")+"."+suffix))["sha256"]==row[kind+"_sha256"]
 cross=(cp/"review/ActualPrefixOriginalAcceptanceCrossbind.json").read_bytes()
 assert ident(cross)=={"bytes":6748,"sha256":"d58d4c0804682e0ebe7f427f4d326ad83bedcfa55054a35d365dfd5ca837b1d6"}
 ap["original_full92/ActualPrefixOriginalAcceptanceCrossbind.json"]=cross
 source=ap[base+".lean"];assert gitblob(source)=="bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647"
 imports=policy.imports(source.decode())
 row={"module":module,"origin":"original_full92_acceptance_originalA6_carrier",
  "status":"historical_official_accepted_key_bound","credit":"Original full92 proof credit retained; exact A6 source/object/trace carrier reused without new replay",
  "source_git_blob":gitblob(source),"all_imports":imports,"imports":[x for x in imports if x.startswith("P196.")],
  "external_imports":[x for x in imports if not x.startswith("P196.")],
  "computed_original_object_trace_key":key,"original_official_accepted_key":key,
  "original_acceptance_source_commit":"92af573a93dc23479019fd189ca711318fb086a1",
  "original_acceptance_report_git_blob":"fe957dc781a172e73ced728f21e2f10a62d5a337",
  "original_acceptance_report_sha256":"8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d",
  "original_acceptance_run":51571338698,"carrier_artifact":17788453198,"carrier_run":51635700482}
 for kind,(suffix,sha,size) in expected.items():row.update({kind+"_path":"accepted_imports/actualprefix/"+base+"."+suffix,kind+"_sha256":sha,kind+"_bytes":size})
 bindings.append(row)
 info={"schema":"original-actualprefix-dependency-bundle-v1","module_binding":row,
  "carrier_artifact":{"id":17788453198,"bytes":22153212,"sha256":"a7431d38d9f5f0aebbcb41a44ada8553a16804954890d4e4ab02ab96664376a1"},
  "native_processes_this_intake":0,"unchanged_import_pairs":["P196.Foundations.LychrelDigitSums","P196.Agent104P620Witness.PrefixInverse"]}
 ap["bundle_manifest.json"]=(json.dumps(info,sort_keys=True,indent=2)+"\n").encode()
 appin=pack(packet/"bundles/actualprefix_original_dependency_bundle.tar.gz",ap)
 apmanifest={**info,"archive":appin,"files":{"actualprefix_original_dependency_bundle.tar.gz":appin},
  "archive_members":[{"path":n,**ident(b)} for n,b in sorted(ap.items())]}
 save(packet/"manifests/actualprefix_bundle_manifest.json",apmanifest)
 all_archives.append({"kind":"originalA6","archive_path":"bundles/actualprefix_original_dependency_bundle.tar.gz",
  "manifest_path":"manifests/actualprefix_bundle_manifest.json","destination":"accepted_imports/actualprefix","pin":appin})
 checks.append({"scope":"originalActualPrefix","module_pairs":1,"accepted_key":key,"unchanged_import_pairs":2,"archive":appin})
 assert len(bindings)==len({b["module"] for b in bindings})==78
 names={b["module"] for b in bindings}
 for b in bindings:assert all(x in names for x in b["imports"]),b["module"]
 dm={"schema":"original0110-exact-original-dependency-pool-v2","status":"PACKAGED_ORIGINAL_BYTES_NO_NEW_NATIVE_WORK",
  "module_count":78,"module_bindings":sorted(bindings,key=lambda b:b["module"]),
  "original32_root_acceptances":32,"original32_source_bound_compiled_dependencies":42,
  "original73_officially_replayed_dependencies":3,"original_full92_accepted_ActualPrefix":1,
  "object_search_roots":["accepted_imports/gate32/lean/.lake/build/lib/lean","accepted_imports/n152/lib","accepted_imports/actualprefix/lean"],
  "pre_and_post_native_source_object_snapshot_entries":156,"all_archive_members_also_snapshotted":True,
  "new_module_count":4,"new_endpoint_count":5,"old_compilations_allowed":False,"old_replays_allowed":False,
  "canonical_verifier_or_policy_changes":False,"native_execution_performed":False}
 save(packet/"dependency_manifest.json",dm);save(st/"original_archives.json",all_archives)
 save(st/"dependency_intake.json",{"status":"EXACT78_ORIGINAL_OBJECT_POOL_READY_NO_NATIVE","checks":checks,"native_processes":0,
  "module_count":78,"source_object_pairs":156,"original32_sources_restored_to_canonical_mirror":74,
  "new_module_count":4,"new_endpoint_count":5})
 print(json.dumps({"status":"EXACT78_ORIGINAL_OBJECT_POOL_READY_NO_NATIVE","modules":78,"archives":[x["pin"] for x in all_archives]}))
if __name__=="__main__":main()
