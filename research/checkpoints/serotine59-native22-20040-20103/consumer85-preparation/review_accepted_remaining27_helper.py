#!/usr/bin/env python3
"""Frozen Remaining27 restoration review; pure-data only with memory outputs."""
from pathlib import Path,PurePosixPath
import ast,hashlib,importlib.util,inspect,io,json,sys
sys.dont_write_bytecode=True
ROOT=Path("/workspace/scratch/e7d374d77b0e");W=ROOT/"work59";C=W/"consumer85_ci";A=W/"accepted_remaining27_recovery"
CHECKS=[];EVIDENCE={}
def digest(raw):return hashlib.sha256(raw).hexdigest()
def check(v,name):
 CHECKS.append({"check":name,"pass":bool(v)})
 if not v:raise AssertionError(name)
def read(path,pin=None):
 raw=path.read_bytes();EVIDENCE[str(path.relative_to(ROOT))]={"bytes":len(raw),"sha256":digest(raw)}
 if pin:check(digest(raw)==pin,"exact input:"+str(path.relative_to(ROOT)))
 return raw
HPIN="b4c1abc6ef6c97fb7b8bdcd0d04b84e648863002f21b14db4ce0c03865835d1f"
BPIN="bce9623de2afda1296b987b63861106167a72cb667cd655e0f220322fa29a123"
FPIN="f8ef37708774ff74add72280e5bfb118543a718fde1c50a18c4a577899dbbbf2"
GPIN="f49e7f9d8d7546ed0f22f73aa692dcbb65927d6c44be17d3975208f56f190ef5"
IPIN="f64a52d13e805a81e19d00d32db1d56efb94c35df0e7ba4f2c924a5e60b7d46d"
hpath=C/"programs/accepted_remaining27.py"
raw=read(hpath,HPIN);binding_raw=read(C/"Remaining27_ACCEPTED.json",BPIN);binding=json.loads(binding_raw)
foundation_raw=read(C/"programs/consumer85_inputs.py",FPIN)
read(C/"programs/module_gate.py",GPIN);read(C/"foundation39/programs/continuation_inputs.py",IPIN)
read(C/"programs/accepted_bindings37.py","5ef93b2e126cf0242b99a91fa07475ca29658040fb64be34b9167f9882859fc6")
read(C/"programs/accepted_core37.py","cebb1a320f6c16330f44a0a3a782980a7b5e76a68c7905ae3a204a6a8a5a6200")
read(C/"Local37_ACCEPTED.json","c22fc1c0a917a1782e83538cfbfdc68735868f06005f8607d38b3bdbb9f5753e")
core=json.loads(read(C/"Core37_ACCEPTED.json","2d35c3fa47a4e0e4ae101f02e52a6b87f666ea202b90ee8321aa48aac8261508"))
read(C/"Remaining27_REQUIRED.json","8f5756bcb26cec610815ebdabd3f892973ff3d20b7f923842b80bab3e8efea5d")
check(len(raw)==11507 and len(binding_raw)==2043,"exact frozen helper/binding sizes")
for name,code in [("remaining27",raw),("foundation",foundation_raw)]:
 tree=ast.parse(code)
 calls=[ast.unparse(n.func) for n in ast.walk(tree) if isinstance(n,ast.Call)]
 check(not any(x.startswith(("subprocess.","os.system","os.exec","os.spawn")) or x=="gate.run_one" for x in calls),name+":no native proof process call")
for fragment in [
 "global_inputs.restore39(","global_inputs.validate_local37(","('accepted_bindings37', args.originalbindings37_package, 106)",
 "('accepted_core37', args.core37_package, 108)","donor_inputs.validate_19963(","donor_inputs.validate_grouped(",
 "donor_inputs.restore_three_imports(","dependencies[relative] == pin and gate.sha(destination) == pin",
 "destination.read_bytes() == source.read_bytes()","shared == 2 and len(dependencies) == 112",
 "bound['accepted_remaining27'].restore(","len(dependencies) == 114","actual == dependencies"]:
 check(fragment in foundation_raw.decode(),"foundation preserves import boundary:"+fragment)
receipt_raw=read(A/"artifact/gate/receipt.json","6f8f51bc4ab89e42c9acb19c0bebe0e5cb3cd35c7dfe04fe45320c55023fff58")
receipt=json.loads(receipt_raw)
read(A/"actual_remaining27_independent_review.json","5b5471aeec191b56e152cf3a39b779cf7ba0ca15538f765bb52d9b6bfcc04d17")
result=json.loads(read(A/"accepted_remaining27_result.json","92bdaed77cecc94a90d5561680a0130a8cffe949e2e909c85a71cd101ad4873d"))
meta=json.loads((A/"github_metadata.json").read_bytes());artifact=meta["artifacts"][0]
check(binding["workflow_run_id"]==meta["run"]["id"]==51667405162 and binding["workflow_head_sha"]==meta["run"]["head_sha"]=="f2848c7d0719c81952eae02b1a32759dd4c0a9b5" and binding["artifact_id"]==artifact["id"]==17800929677,"descriptor exact actual run/head/artifact")
check(binding["artifact_name"]==artifact["name"] and binding["artifact_zip_bytes"]==artifact["size_in_bytes"]==51606538 and "sha256:"+binding["artifact_zip_sha256"]==artifact["digest"],"descriptor exact artifact name/size/digest")
check(binding["receipt_sha256"]==digest(receipt_raw) and binding["object_sha256"]==receipt["object_sha256"]==result["object_sha256"] and binding["object_bytes"]==result["object_bytes"]==11185392,"descriptor exact accepted receipt/object")
check(binding["accepted_result_sha256"]==EVIDENCE[str((A/"accepted_remaining27_result.json").relative_to(ROOT))]["sha256"] and binding["independent_review_sha256"]==EVIDENCE[str((A/"actual_remaining27_independent_review.json").relative_to(ROOT))]["sha256"],"descriptor actual independent acceptance records")
meta_path=W/"reviews/remaining27_helper_artifact_metadata.json"
metadata_raw=(json.dumps(artifact,indent=2)+"\n").encode()
if meta_path.exists():check(meta_path.read_bytes()==metadata_raw,"existing derived API metadata identical")
else:meta_path.write_bytes(metadata_raw)
EVIDENCE[str(meta_path.relative_to(ROOT))]={"bytes":len(metadata_raw),"sha256":digest(metadata_raw),"derived_from":"accepted_remaining27_recovery/github_metadata.json.artifacts[0]"}
zip_path=A/(artifact["name"]+".zip")
check(zip_path.stat().st_size==51606538,"original accepted rawZIP size")
donor_intake=json.loads(read(W/"remaining27_accepted_ci/intake.json","8febf67288200c2ce6af1abd59fe2005c4b3c6ddd4951738debc566ced3d6805"))
core_receipt=json.loads(read(W/"accepted_core37_recovery/artifact/gate/receipt.json",core["receipt_sha256"]))
base106=dict(core_receipt["dependencies"])
base108={**base106,core["module"].replace(".","/")+".lean":core["source_sha256"],core["module"].replace(".","/")+".olean":core["object_sha256"]}
donor_dependencies=dict(receipt["dependencies"]);shared=set(base108)&set(donor_dependencies)
check(len(base106)==106 and len(base108)==108 and len(donor_dependencies)==6 and len(shared)==2,"actual106→108 plus two shared RupComposition files")
check(shared=={"P196/FoldedDFAMonitor/Native22Refutation/RupComposition"+s for s in [".lean",".olean"]},"only shared generic source/object pair")
check(all(base108[n]==donor_dependencies[n] for n in shared),"old and donor shared source/object hashes identical")
foundation={**base108,**donor_dependencies}
check(len(foundation)==112 and all(foundation[k]==v for k,v in base108.items()),"112-file prerequisite retains all108 old pins")
def load_module(name,path):
 spec=importlib.util.spec_from_file_location(name,path);module=importlib.util.module_from_spec(spec)
 sys.modules[name]=module;spec.loader.exec_module(module);return module
inputs=load_module("continuation_inputs",C/"foundation39/programs/continuation_inputs.py")
gate=load_module("module_gate",C/"programs/module_gate.py")
helper=load_module("independent_accepted_remaining27",hpath)
check(list(inspect.signature(helper.restore).parameters)==["artifact","metadata_path","donor_dependencies","donor_intake","envroot","run","dependencies","limits","lean_pin"],"exact nine-argument restoration API")
files={};directories=set()
class MemoryWriter(io.BytesIO):
 def __init__(self,name):super().__init__();self.name=name
 def __exit__(self,*args):
  files[self.name]=self.getvalue();return super().__exit__(*args)
class MemoryPath:
 def __init__(self,path):self.path=PurePosixPath(path)
 def __str__(self):return str(self.path)
 def __truediv__(self,path):return MemoryPath(self.path/path)
 @property
 def parent(self):return MemoryPath(self.path.parent)
 def mkdir(self,parents=False,exist_ok=False):
  assert exist_ok or str(self) not in directories
  directories.add(str(self))
 def open(self,mode):
  assert mode=="xb" and str(self) not in files
  return MemoryWriter(str(self))
 def chmod(self,mode):assert mode==0o444
dependencies=dict(foundation)
restored=helper.restore(zip_path,meta_path,dict(donor_dependencies),donor_intake,MemoryPath("/review/imports"),MemoryPath("/review/run"),dependencies,receipt["limits"],receipt["tools"]["lean_sha256"])
rel=helper.MODULE.replace(".","/")
check(len(dependencies)==114 and all(dependencies[k]==v for k,v in foundation.items()) and set(dependencies)-set(foundation)=={rel+".lean",rel+".olean"},"exact112→114; every old pin preserved")
check(sum(n.endswith(".lean") for n in dependencies)==45 and sum(n.endswith(".olean") for n in dependencies)==45,"exact45 source/object foundation modules")
for suffix,pin,size in [(".lean",binding["source_sha256"],560991),(".olean",binding["object_sha256"],11185392)]:
 p="/review/imports/"+rel+suffix
 check(digest(files[p])==pin and len(files[p])==size,"same accepted restored target:"+suffix)
prefix="/review/run/prerequisite/Remaining27/"
check(files[prefix+"receipt.json"]==receipt_raw and files[prefix+"binding.json"]==binding_raw and files[prefix+"artifact_metadata.json"]==metadata_raw,"original receipt/binding/API evidence exact")
for name in ["ImportedAudit.lean","compile.log","replay.log","audit.log"]:
 check(files[prefix+name]==(A/"artifact/gate"/name).read_bytes(),"exact original acceptance evidence:"+name)
check(len(files)==9 and len(restored["evidence_pins"])==7 and all(p in files and digest(files[p])==pin for p,pin in restored["evidence_pins"].items()),"two restored targets and seven exactly pinned evidence files")
check(restored["record"]=={"status":"ACTUAL_ACCEPTED_OBJECT_RESTORED","module":helper.MODULE,"source_sha256":helper.SOURCE,"object_sha256":binding["object_sha256"],"endpoint_count":81,"receipt_sha256":binding["receipt_sha256"],"artifact_sha256":binding["artifact_zip_sha256"],"artifact_id":17800929677,"workflow_run_id":51667405162,"new_native_calls":0},"returned acceptance provenance exact")
output_pins={p:{"bytes":len(b),"sha256":digest(b)} for p,b in files.items()}
negatives=[]
def reject(name,path,donor,prior,error):
 files.clear();directories.clear();snapshot=dict(prior)
 try:helper.restore(path,meta_path,donor,donor_intake,MemoryPath("/review/imports"),MemoryPath("/review/run"),prior,receipt["limits"],receipt["tools"]["lean_sha256"])
 except RuntimeError as exc:
  check(str(exc)==error,name+":correct reason")
  check(not files and not directories and prior==snapshot,name+":zero target/evidence/directory writes or dependency changes")
  negatives.append({"case":name,"reason":str(exc),"target_writes":0,"evidence_writes":0,"directory_writes":0})
 else:raise AssertionError(name+":unexpected acceptance")
changed_donor=dict(donor_dependencies);changed_foundation=dict(foundation);key=next(iter(changed_donor))
changed_donor[key]=changed_foundation[key]="0"*64
reject("jointly substituted donor and foundation hash",zip_path,changed_donor,changed_foundation,"Actual Remaining27 accepted donor closure differs")
reject("wrong artifact bytes",W/"core37_delivery/original_core37_ci.tar.gz",dict(donor_dependencies),dict(foundation),"Outer archive identity differs")
for path,pin in [(hpath,HPIN),(C/"Remaining27_ACCEPTED.json",BPIN),(C/"programs/consumer85_inputs.py",FPIN)]:
 check(digest(path.read_bytes())==pin,"reviewed source stays unchanged:"+path.name)
report={
 "schema":"p196-r59-accepted-remaining27-restoration-independent-review-v1",
 "status":"PASS_SOURCE_AND_PURE_DATA_RESTORE_OUTER_INTAKE_DESCRIPTOR_PIN_REQUIRED",
 "helper_sha256":HPIN,"binding_sha256":BPIN,"foundation_helper_sha256":FPIN,"parser_module_sha256":GPIN,
 "checks_passed":len(CHECKS),"checks":CHECKS,"mismatches":[],
 "actual_receipt_sha256":binding["receipt_sha256"],"actual_object_sha256":binding["object_sha256"],
 "actual_zip_sha256":binding["artifact_zip_sha256"],"actual_independent_review_reused_sha256":binding["independent_review_sha256"],
 "foundation_transition":{"original_core37_inputs":106,"plus_accepted_core37":108,"shared_donor_files":2,"plus_two_new_accepted_donor_pairs":112,"plus_accepted_remaining27":114,"module_count":45,"old_pins_preserved":True},
 "restoration_result":restored["record"],"output_pins":output_pins,"negative_controls":negatives,
 "source_conclusions":{"old_restoration_helpers_unchanged":True,"current_actual_donors_validated_before_merge":True,"shared_RupComposition_requires_hash_and_byte_equality":True,"same_original_object_restored":True,"first_root_member_paths_exact":True,"actual_three_stage_receipt_logs_and81_audits_matched":True,"old_native_calls_in_restoration":False},
 "caller_condition":"The final immutable intake must include Remaining27_ACCEPTED.json SHA256 bce9623de2afda1296b987b63861106167a72cb667cd655e0f220322fa29a123 in frozen_files; the driver must preserve that pin and exact114-file foundation at stage boundaries. Driver/native-loop review is assigned separately.",
 "scope":"One pure-data restoration into memory. The605MB old foundation was not restored, and no old proof process or new mathematical acceptance audit ran. Existing acceptance evidence was matched to exact input bytes.",
 "input_evidence":EVIDENCE,"review_script_sha256":digest(Path(__file__).read_bytes()),
 "native_runs":0,"old_proof_native_reaudits":0,"network_calls":0,"target_disk_restorations":0}
out=W/"reviews/accepted_remaining27_helper_independent_review.json"
raw=(json.dumps(report,indent=2,sort_keys=True)+"\n").encode();out.write_bytes(raw)
print(json.dumps({"status":report["status"],"checks":len(CHECKS),"report_path":str(out),"report_sha256":digest(raw),"report_bytes":len(raw),"script_sha256":report["review_script_sha256"]},sort_keys=True))

