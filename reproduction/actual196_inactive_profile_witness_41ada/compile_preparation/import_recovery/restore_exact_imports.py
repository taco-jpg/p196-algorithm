#!/usr/bin/env python3
"""Restore only nine source-bound accepted import pairs; no proof process or ledger write."""
from pathlib import Path, PurePosixPath
import hashlib, json, os, stat, zipfile

ROOT=Path("/workspace/scratch/41adaf5a294f")
HERE=ROOT/"inactive_tail_concrete_witness/import_recovery"
BASE=ROOT/"anchored_successor_normalization/native/lean"
ARCHIVE=HERE/"original_artifact/P196_NativeClosureFactoring_Kernel_PASS_51650861195.zip"
LOCATOR=ROOT/"inactive_tail_constructor/derivative/reviews/profile_witness_dependency_locators.json"
INVENTORY=HERE/"prospective_inventory.json"
LOCATOR_SHA="f748a34e6dfdc9c480d11ff3041a49b2bff478bd67143cd98a53c261e7626f60"
INVENTORY_SHA="1fc93f4def5eaa118276cd97cf13fd5cb7ebf909c9366b23fbfc89350d6ce883"
ARCHIVE_SHA="b794ce5e2285dda86b4e8124146f1bd7ca9a340a802d8a8d2a513f5597f6a08d"
FACTORING_MANIFEST_SHA="a05489e7967057e07dcb57faa86af0303d74350dd909a74cfcec2c9590317fc7"
FACTORING_REPORT_SHA="ebf278d043ec46d3600922adecdcb6023be58ec4f66afeb1f6da14a63ba1d7ea"
NATIVE_REPORT_SHA="177d67d95525e0fdd38e277a21019f57ee9b965e0d55fc333c56878478516a38"
NATIVE_COMPILE_SHA="791c3ef0eda539f191f55f908aa8e24efffe5cf53f995a2566765acc06b5edc3"
COMPILER="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
PREFIX="P196.FoldedDFAMonitor.NativeEncodingCompleteness."
WANTED={PREFIX+n for n in ["FactoredNativeClosure","OutputFirstNativeClosure","NativeClosureFactorTable","SourceUnionNativeClosure","SourceUnionFactorTable","IncomingProfileNormalization","IncomingProfileTable","IncomingProfileQuotient","IncomingProfileQuotientTable"]}
def need(ok,msg):
 if not ok:raise RuntimeError(msg)
def digest(b):return hashlib.sha256(b).hexdigest()
def file_digest(p):
 with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def regular(p):
 need(p.is_file() and not p.is_symlink(),"missing regular immutable file: "+str(p))
 return p.read_bytes()
def checked(p,h):
 b=regular(p);need(digest(b)==h,"input identity mismatch: "+str(p));return b
def snapshot(pins):
 for p,h in pins.items():need(file_digest(Path(p))==h,"protected input changed: "+p)
 return dict(pins)
def write_new(p,b):
 need(not p.exists(),"receipt already exists: "+str(p));p.parent.mkdir(parents=True,exist_ok=True)
 with p.open("xb") as f:f.write(b);f.flush();os.fsync(f.fileno())
def enc(d):return (json.dumps(d,indent=2,sort_keys=True)+"\n").encode()
def main():
 receipt=HERE/"accepted_imports_restoration.json"
 need(not receipt.exists(),"reuse the completed restoration receipt")
 loc=json.loads(checked(LOCATOR,LOCATOR_SHA));inv=json.loads(checked(INVENTORY,INVENTORY_SHA))
 need(loc["status"]=="PASS_READ_ONLY_LOCATOR_BINDINGS","locator status")
 need(inv["dependency_count"]==76 and inv["complete_closure_count"]==77,"exact import scope")
 need(set(inv["missing_accepted_modules"])==WANTED and len(inv["missing_accepted_modules"])==9,"nine-module allowlist")
 need(set(x["module"] for x in loc["modules"])==WANTED and len(loc["modules"])==9,"locator allowlist")
 native_root=ROOT/"inactive_tail_canonicalization/native_witness"
 native=json.loads(checked(native_root/"verification.json",NATIVE_REPORT_SHA))
 need(native["status"]=="PASS" and native["module_count"]==1 and native["fresh_kernel_replays"]==1 and native["fresh_endpoint_audits"]==5 and native["incomplete_modules"]==0,"actual accepted NativeWitness prerequisite")
 cr=json.loads(checked(native_root/"compile_history/native_witness/attempt_0002/receipt.json",NATIVE_COMPILE_SHA))
 need(cr["status"]=="COMPILER_SUCCESS" and cr["protected_inputs_before"]==cr["protected_inputs_after"],"actual prerequisite compile receipt")
 prior=dict(cr["protected_inputs_after"])
 native_obj=BASE/"P196/FoldedDFAMonitor/AnchoredReachableOrder/InactiveTailNativeWitness.olean"
 prior[str(native_obj)]="fe848767afc6bf93ae7baefa74ab73c9c8ed2e0ab828a4938802c64a5810c3a2"
 before=snapshot(prior)
 need(ARCHIVE.is_file() and not ARCHIVE.is_symlink() and ARCHIVE.stat().st_size==10411984 and file_digest(ARCHIVE)==ARCHIVE_SHA,"original five-module archive")
 payloads={};original_receipts=[];factoring_keys={}
 with zipfile.ZipFile(ARCHIVE) as z:
  names=z.namelist();need(len(names)==53 and len(names)==len(set(names)),"original archive member set")
  for entry in z.infolist():
   p=PurePosixPath(entry.filename)
   need(not p.is_absolute() and ".." not in p.parts and "\\" not in entry.filename and not stat.S_ISLNK(entry.external_attr>>16),"unsafe archive path")
  need(z.testzip() is None,"original archive CRC")
  am_raw=z.read("accepted-native-closure-factoring-objects/accepted_objects.json")
  need(digest(am_raw)==FACTORING_MANIFEST_SHA,"accepted five-module manifest")
  need(am_raw==checked(ROOT/loc["factoring_manifest"]["path"],FACTORING_MANIFEST_SHA),"retained accepted manifest")
  am=json.loads(am_raw);ar_raw=z.read("native-closure-factoring-verification.json")
  need(digest(ar_raw)==FACTORING_REPORT_SHA and am["report_sha256"]==FACTORING_REPORT_SHA,"original factoring report")
  need(ar_raw==checked(Path(loc["reports"]["factoring"]["path"]),FACTORING_REPORT_SHA),"retained primary report")
  ar=json.loads(ar_raw)
  need(ar["status"]=="passed" and not ar["errors"] and ar["source_commit"]==am["source_commit"],"original factoring PASS")
  kr=ar["phases"]["kernel_replay"]
  need(kr["status"]=="passed" and kr["module_count"]==5 and kr["requested_replay_count"]==5 and kr["incomplete_count"]==0 and not kr["errors"],"original five replay identities")
  am_by={x["module"]:x for x in am["modules"]}
  for row in loc["modules"]:
   module=row["module"]
   if "files" in row:
    files={}
    for k,pin in row["files"].items():
     data=checked(Path(pin["path"]),pin["sha256"]);need(len(data)==pin["bytes"],"local evidence size: "+module+"/"+k);files[k]=data
    source,ob=files["source"],files["object"];official=json.loads(files["official_receipt"]);compile_receipt=json.loads(files["compile_receipt"])
    need(compile_receipt["status"]=="COMPILER_SUCCESS" and compile_receipt["source_sha256"]==digest(source) and compile_receipt["object_sha256"]==digest(ob),"actual four-module compile")
    need(official["module"]==module and official["status"]=="PASS" and official["before"]==official["after"],"actual four-module official receipt")
    need(official["compiler_sha256"]==COMPILER and official["checker_sha256"]==CHECKER and official["source_recompile"] is False,"accepted compiler/checker boundary")
    need(official["before"][module]=={"source":digest(source),"object":digest(ob)},"accepted target source/object")
    original_receipts.append((module,official,row["files"]["official_receipt"]["sha256"]))
   else:
    source=checked(Path(row["source"]["path"]),row["source"]["sha256"])
    ob=z.read(row["object"]["archive_member"])
    need(len(source)==row["source"]["bytes"] and len(ob)==row["object"]["bytes"] and digest(ob)==row["object"]["sha256"],"factoring payload")
    amrow=am_by[module]
    need(amrow["accepted_key"]==row["accepted_key"]==kr["accepted_module_keys"][module],"historical accepted key")
    for name,data in [("source.lean",source),("module.olean",ob)]:
     need(amrow["files"][name]=={"sha256":digest(data),"bytes":len(data)},"source/object acceptance binding")
    archive_source=z.read(row["object"]["archive_member"].replace("module.olean","source.lean"))
    need(archive_source==source,"archived exact source")
    factoring_keys[module]=row["accepted_key"]
   need(len(ob)>=64 and ob[:5]==b"olean","genuine original object")
   payloads[module]=(source,ob)
 complete={}
 for row in inv["ordered_modules"]:
  m=row["module"]
  source=checked(Path(row["source_path"]),row["source_sha256"])
  need(len(source)==row["source_bytes"],"prospective source size")
  if m==inv["new_module"]:continue
  source_path=BASE.joinpath(*m.split(".")).with_suffix(".lean")
  object_path=source_path.with_suffix(".olean")
  if m in payloads:
   need(payloads[m][0]==source,"new import source mismatch")
   object_sha=digest(payloads[m][1])
  else:
   need(regular(source_path)==source,"existing source mismatch")
   object_sha=file_digest(object_path)
   need(prior.get(str(source_path))==digest(source),"preserved compile-time source expectation: "+m)
   need(prior.get(str(object_path))==object_sha,"preserved compile-time object expectation: "+m)
  complete[m]={"source":digest(source),"object":object_sha}
 need(len(complete)==76,"complete accepted import scope")
 for module,official,_ in original_receipts:
  for m,pins in official["before"].items():
   need(m in complete and complete[m]==pins,"original accepted closure differs: "+module+" -> "+m)
 before=snapshot(prior)
 installs=[]
 for module in inv["missing_accepted_modules"]:
  source,ob=payloads[module];stem=BASE.joinpath(*module.split("."))
  for kind,data,target in [("source",source,stem.with_suffix(".lean")),("object",ob,stem.with_suffix(".olean"))]:
   if target.exists():
    need(regular(target)==data,"refuse changing existing import: "+str(target));mode="EXACT_EXISTING_BYTES_REUSED"
   else:
    write_new(target,data);mode="RESTORED_EXACT_ACCEPTED_BYTES"
   need(regular(target)==data,"installed byte readback")
   installs.append({"module":module,"kind":kind,"path":str(target),"bytes":len(data),"sha256":digest(data),"mode":mode})
 after=snapshot(prior)
 need(after==before,"prior protected files changed")
 result={"schema":"p196-profile-witness-nine-accepted-imports-restoration-v1","status":"PASS_EXACT_SOURCE_OBJECT_RESTORATION","module_count":9,"modules":inv["missing_accepted_modules"],
 "archive":{"library_file_id":"libfile_43d9c2ac10b0819181b5b5d5a3d7978f","version":0,"path":str(ARCHIVE),"bytes":10411984,"sha256":ARCHIVE_SHA,"members":53,"crc":"PASS"},
 "locator_sha256":LOCATOR_SHA,"prospective_inventory_sha256":INVENTORY_SHA,"factoring_manifest_sha256":FACTORING_MANIFEST_SHA,"factoring_report_sha256":FACTORING_REPORT_SHA,
 "native_witness_report_sha256":NATIVE_REPORT_SHA,"original_local_official_receipts":[{"module":m,"sha256":h} for m,_,h in original_receipts],
 "historical_factoring_keys":factoring_keys,"historical_keys_or_traces_reassigned":False,"ledger_writes":0,
 "protected_files":installs,"prior_protected_inputs_before":before,"prior_protected_inputs_after":after,"prior_protected_inputs_unchanged":True,
 "complete_dependency_count":76,"complete_closure_count":77,"accepted_dependency_identities":complete,
 "restorer_sha256":file_digest(Path(__file__)),"source_compilations":0,"official_replays":0,"finite_table_rechecks":0,"solver_queries":0}
 write_new(receipt,enc(result))
 print(json.dumps({"status":result["status"],"receipt":str(receipt),"sha256":file_digest(receipt),"accepted_pairs":9,"protected_prior_files":len(before)},sort_keys=True))
if __name__=="__main__":main()

