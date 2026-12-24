"""Source plus pure-data review of accepted_core37; no native proof execution."""
from pathlib import Path,PurePosixPath
import ast,hashlib,importlib.util,inspect,io,json,sys
sys.dont_write_bytecode=True
ROOT=Path("/workspace/scratch/e7d374d77b0e")
W=ROOT/"work59";PREP=W/"consumer64_preparation"
PACKAGE=ROOT/"publication59/accepted-core37/P196_Serotine59_Core37_Accepted_51663458755.tar.gz"
H=PREP/"accepted_core37.py";B=W/"Core37_ACCEPTED.json"
HPIN="cebb1a320f6c16330f44a0a3a782980a7b5e76a68c7905ae3a204a6a8a5a6200"
BPIN="2d35c3fa47a4e0e4ae101f02e52a6b87f666ea202b90ee8321aa48aac8261508"
checks=[];evidence={}
def sha(b):return hashlib.sha256(b).hexdigest()
def check(n,v):
 checks.append({"check":n,"pass":bool(v)})
 if not v:raise AssertionError(n)
def read(p,pin=None):
 raw=p.read_bytes();evidence[str(p.relative_to(ROOT))]={"bytes":len(raw),"sha256":sha(raw)}
 if pin:check("pin:"+str(p.relative_to(ROOT)),sha(raw)==pin)
 return raw
hraw=read(H,HPIN);braw=read(B,BPIN);binding=json.loads(braw)
read(PACKAGE,"2b40da848c9cdbc05c510a6ecf46bf3183f5347fc1407d3100db8d38f90c0410")
template=read(PREP/"accepted_bindings37_original.py","5ef93b2e126cf0242b99a91fa07475ca29658040fb64be34b9167f9882859fc6")
derivation=json.loads(read(PREP/"accepted_core37_derivation.json"))
generator=read(PREP/"prepare_accepted_core37.py");ast.parse(generator)
tree=ast.parse(hraw)
check("helper_descriptor_sizes",len(hraw)==11126 and len(braw)==1072)
check("derivation_pins",derivation["helper_sha256"]==HPIN and derivation["template_sha256"]==sha(template) and derivation["required_original_dependency_file_count"]==106 and derivation["restored_dependency_file_count"]==108)
check("no_native_controller_import",all(n.module in {"pathlib"} for n in tree.body if isinstance(n,ast.ImportFrom)) and all(x.name in {"hashlib","json","re","continuation_inputs"} for n in tree.body if isinstance(n,ast.Import) for x in n.names))
def load(name,path):
 spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);sys.modules[name]=m;spec.loader.exec_module(m);return m
ip=ROOT/"publication59/accepted-core37/payload/intake/programs/continuation_inputs.py"
read(ip,"c457f8e8ade39d7d8b1bf011634d1158f9dafd2c8d8fe169ff8c6c4c6239337c")
inputs=load("continuation_inputs",ip)
helper=load("independent_accepted_core37_helper",H)
check("exact_six_argument_API",list(inspect.signature(helper.restore).parameters)==["package","envroot","run","dependencies","expected_limits","lean_pin"])
check("descriptor_at_expected_parent_path",Path(helper.__file__).resolve().parent.parent/"Core37_ACCEPTED.json"==B)
receipt_path=W/"accepted_core37_recovery/artifact/gate/receipt.json"
receipt_raw=read(receipt_path,"8298c260b0f779da5ed1d73b5bb668b02a800df2517405c82895692064a9016e")
g=json.loads(receipt_raw)
check("descriptor_pins_actual_package_and_receipt",binding["package_sha256"]==evidence[str(PACKAGE.relative_to(ROOT))]["sha256"] and binding["package_bytes"]==1137412 and binding["manifest_sha256"]=="c4c87064c2dabccbb8c73d915d834d15068d55bfe9aa55ed7b29d5277fd9aae8" and binding["manifest_file_count"]==208 and binding["receipt_sha256"]==sha(receipt_raw))
check("descriptor_actual_source_object",binding["module"]==g["module"] and binding["source_sha256"]==g["source_sha256"] and binding["object_sha256"]==g["object_sha256"])
files={};directories=set()
class MemoryWriter(io.BytesIO):
 def __init__(self,name):super().__init__();self.name=name
 def __exit__(self,*args):
  files[self.name]=self.getvalue();return super().__exit__(*args)
class MemoryPath:
 def __init__(self,p):self.p=PurePosixPath(p)
 def __str__(self):return str(self.p)
 def __truediv__(self,p):return MemoryPath(self.p/p)
 @property
 def parent(self):return MemoryPath(self.p.parent)
 def mkdir(self,parents=False,exist_ok=False):
  assert exist_ok or str(self) not in directories
  directories.add(str(self))
 def open(self,mode):
  assert mode=="xb" and str(self) not in files
  return MemoryWriter(str(self))
 def chmod(self,mode):assert mode==0o444
# One genuine restore, with output restricted to in-memory byte sinks.
dependencies=dict(g["dependencies"]);before=dict(dependencies)
result=helper.restore(PACKAGE,MemoryPath("/review/env"),MemoryPath("/review/run"),dependencies,g["limits"],g["tools"]["lean_sha256"])
rel=helper.MODULE.replace(".","/")
check("106_old_pins_preserved_108_after",len(before)==106 and len(dependencies)==108 and all(dependencies[k]==v for k,v in before.items()) and set(dependencies)-set(before)=={rel+".lean",rel+".olean"})
check("exact_source_restored",sha(files["/review/env/"+rel+".lean"])==helper.SOURCE_SHA256==binding["source_sha256"] and len(files["/review/env/"+rel+".lean"])==17756)
check("same_object_restored",sha(files["/review/env/"+rel+".olean"])==helper.OBJECT_SHA256==binding["object_sha256"] and len(files["/review/env/"+rel+".olean"])==414656)
prefix="/review/run/prerequisite/OriginalCore37/"
check("same_actual_receipt",files[prefix+"receipt.json"]==receipt_raw)
check("exact_descriptor_preserved",files[prefix+"Core37_ACCEPTED.json"]==braw)
check("ten_output_files_eight_evidence_files",len(files)==10 and len(result["evidence_pins"])==8)
check("all_returned_evidence_pins_bind_restored_bytes",all(p in files and sha(files[p])==h for p,h in result["evidence_pins"].items()))
for n in ["ImportedAudit.lean","compile.log","replay.log","audit.log"]:
 check("original_evidence_unchanged:"+n,files[prefix+n]==(receipt_path.parent/n).read_bytes())
check("restoration_record_exact",result["record"]=={"status":"ACTUAL_ACCEPTED_OBJECT_RESTORED","module":g["module"],"package_sha256":binding["package_sha256"],"package_bytes":1137412,"manifest_sha256":binding["manifest_sha256"],"receipt_sha256":sha(receipt_raw),"source_sha256":binding["source_sha256"],"object_sha256":binding["object_sha256"],"endpoint_count":3,"original_run_id":51663458755,"original_job_id":159698081312,"original_artifact_id":17799133673,"new_native_calls":0})
successful_output_pins={p:{"bytes":len(b),"sha256":sha(b)} for p,b in files.items()}

negative_controls=[]
def reject_before_outputs(name,package,prior,expected_error):
 files.clear();directories.clear();before_prior=dict(prior)
 try:
  helper.restore(package,MemoryPath("/review/env"),MemoryPath("/review/run"),prior,g["limits"],g["tools"]["lean_sha256"])
 except RuntimeError as exc:
  check(name+":correct_rejection",str(exc)==expected_error)
  check(name+":no_target_or_evidence_writes",not files and not directories)
  check(name+":prerequisite_mapping_unchanged",prior==before_prior)
  negative_controls.append({"case":name,"error":str(exc),"target_writes":0,"evidence_writes":0,"directory_writes":0})
 else:
  raise AssertionError(name+":unexpected_acceptance")
wrong_dependencies=dict(before);wrong_key=next(iter(wrong_dependencies));wrong_dependencies[wrong_key]="0"*64
reject_before_outputs("wrong_old_dependency",PACKAGE,wrong_dependencies,"Accepted Core37 source/object dependency closure differs")
reject_before_outputs("wrong_outer_package",W/"core37_delivery/original_core37_ci.tar.gz",dict(before),"Outer archive identity differs")
for p,pin in [(H,HPIN),(B,BPIN),(PACKAGE,binding["package_sha256"])]:
 check("review_inputs_remain_unchanged:"+str(p.relative_to(ROOT)),sha(p.read_bytes())==pin)
report={
 "schema":"p196-r59-accepted-core37-helper-independent-review-v1",
 "status":"PASS_SOURCE_AND_PURE_DATA_RESTORE_CALLER_DESCRIPTOR_PIN_REQUIRED",
 "review_scope":"One pure-data restore into in-memory byte sinks, source review, and two rejection controls; no native proof execution or re-audit.",
 "reviewed_helper":{"path":str(H),"sha256":HPIN,"bytes":len(hraw)},
 "reviewed_descriptor":{"path":str(B),"sha256":BPIN,"bytes":len(braw)},
 "reviewed_package":{"path":str(PACKAGE),"sha256":binding["package_sha256"],"bytes":binding["package_bytes"]},
 "script":{"path":str(Path(__file__).resolve()),"sha256":sha(Path(__file__).read_bytes())},
 "source_review":{
  "six_argument_API":["package","envroot","run","dependencies","expected_limits","lean_pin"],
  "archive_safety":"Pinned outer archive, unique safe regular members, exact manifest inventory and per-member hashes; no extractall.",
  "before_write_validation":"Descriptor/proof identity, exact actual receipt, all package members,106 old dependencies, accepted111 prerequisite,3 executed stages, same object and exact3 imported audit evidence checked before any target mkdir/open.",
  "same_object":"Exact accepted414656-byte object b23a550857a0463d5638161c21e5ce23726756a4114684561804ac3dc1cee0ff imported without execution.",
  "scope":"Exactly source/object pair of accepted OriginalCore37;106 old dependency pins retained,108 total.",
  "caller_contract":"The frozen calling intake must pin Core37_ACCEPTED.json SHA256 2d35c3fa47a4e0e4ae101f02e52a6b87f666ea202b90ee8321aa48aac8261508 before invocation and preserve that pin at later boundaries. The six-argument helper intentionally reads its descriptor from parent of its programs directory.",
  "caller_review":"Not performed here; caller is a separately owned, unfinished package.",
  "blocking_defects":[]
 },
 "restore_result":result["record"],
 "successful_output_pins":successful_output_pins,
 "negative_controls":negative_controls,
 "checks":checks,"check_count":len(checks),"mismatches":[],
 "input_evidence":evidence,
 "native_processes":0,"old_proof_reaudits":0,"restorations_into_filesystem":0,
 "generator_executions":0,"network_calls":0
}
out=W/"reviews/accepted_core37_helper_independent_review.json"
out.parent.mkdir(parents=True,exist_ok=True)
raw=(json.dumps(report,indent=2,sort_keys=True)+"\n").encode()
out.write_bytes(raw)
print(json.dumps({"status":report["status"],"checks":len(checks),"report_path":str(out),"report_sha256":sha(raw),"report_bytes":len(raw),"script_sha256":report["script"]["sha256"],"negative_controls":negative_controls},sort_keys=True))

