#!/usr/bin/env python3
"""Rebind only the reviewed prospective forced proof body; preserve original controls."""
from pathlib import Path
import ast,difflib,hashlib,json,re,zipfile
BASE=Path("/tmp/p196-r24-future5-controls")
ROOT=Path("/workspace/scratch/ee28969dc423")
OUT=ROOT/"evidence/future5_control_review"
REPAIR=ROOT/"completewidth/forced_prefix_inlet/revisions/tactic_repair001"
OLD="54a46afcab4e159f9fa06bf9213aa44f5a7e7f37a999ee00b4606c93f36102ba"
NEW="4c764bbc000694fe35f48452592226ef95f6cb193b4d3062236045c0ca4d88a1"
def digest(b):return hashlib.sha256(b).hexdigest()
def pin(p):
 p=Path(p);b=p.read_bytes();return {"path":str(p),"bytes":len(b),"sha256":digest(b)}
def data(v):return (json.dumps(v,indent=2,sort_keys=True)+"\n").encode()
history=json.loads((OUT/"original_controls_manifest.json").read_text())
assert history["archive"]["sha256"]=="040a91b77a769c3921a7715cfa86b7c2d2d5f41be5dc2074ee0bd74e25a52a80"
assert pin(Path(history["archive"]["path"]))["sha256"]==history["archive"]["sha256"]
with zipfile.ZipFile(history["archive"]["path"]) as z: prior={n:z.read(n) for n in z.namelist()}
def replace(p,b):
 p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists() and p.read_bytes()!=b:
  rel=p.relative_to(BASE).as_posix()
  assert rel in prior and p.read_bytes()==prior[rel], "Unrecorded existing change: "+str(p)
 p.write_bytes(b)
def fresh(p,b):
 p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,str(p)
 else:p.write_bytes(b)
assert not list(BASE.glob("*/attempts/*/attempt*/started.json"))
assert not list(BASE.glob("*/attempts/*/attempt*/final.json"))
review=json.loads((REPAIR/"root_source_repair_review.json").read_text())
assert pin(REPAIR/"root_source_repair_review.json")["sha256"]=="8cd8b748dc6c41bb908c9eac2ec4827db6346263f66dc1f3876035125c2e9cb0"
assert review["status"]=="PASS_SOURCE_REPAIR_REVIEW_NATIVE_PENDING" and review["original_source_sha256"]==OLD and review["repaired_source_sha256"]==NEW
spec=json.loads(prior["consumer_spec.json"]); old_spec=pin(BASE/"consumer_spec.json")
original_target=dict(spec["targets"]["forced"]); target=spec["targets"]["forced"]
copy_root=BASE/"revisions/forced_tactic_repair001"
copies={}
for name in ["repair_manifest.json","root_source_repair_review.json","source_repair.patch","closure_tactic_audit.json","runtime_source_inventory.json"]:
 p=copy_root/name;fresh(p,(REPAIR/name).read_bytes());copies[name]=pin(p)
source_path=copy_root/"EightBulkForcedPrefixInletMismatch.lean.txt"
fresh(source_path,(REPAIR/"P196/NeutralNineCap/EightBulkForcedPrefixInletMismatch.lean").read_bytes())
assert pin(source_path)["sha256"]==NEW
repair={"original_source":dict(target["source"]),"original_review":dict(target["source_review"]),
 "record":copies["repair_manifest.json"],"review":copies["root_source_repair_review.json"],
 "patch":copies["source_repair.patch"],"closure_audit":copies["closure_tactic_audit.json"],
 "runtime_source_inventory":copies["runtime_source_inventory.json"]}
target["source"]=pin(source_path);target["source_repair"]=repair
target["bound_files"]=target["bound_files"]+[pin(source_path)]+list(copies.values())
spec["prospective_forced_tactic_repair"]={"original_source_sha256":OLD,"repaired_source_sha256":NEW,"changed_sites":2,"root_review":copies["root_source_repair_review.json"],"actual_compiler_failure_claimed":False,"native_processes_launched":0}
replace(BASE/"consumer_spec.json",data(spec));spec_pin=pin(BASE/"consumer_spec.json")
old_function='''    review = read(TARGET_SPEC['source_review']['path'])
    need(review['status'] == 'SOURCE_ONLY_PASS' and review['source']['sha256'] == SOURCE_SHA,
         'Reused source review differs')
'''
new_function='''    review = read(TARGET_SPEC['source_review']['path'])
    repair = TARGET_SPEC.get('source_repair')
    if repair is None:
        need(review['status'] == 'SOURCE_ONLY_PASS' and review['source']['sha256'] == SOURCE_SHA,
             'Reused source review differs')
    else:
        need(TARGET_KEY == 'forced', 'Unexpected prospective source repair')
        for pin in repair.values():
            need(pin in TARGET_SPEC['bound_files'], 'Repair evidence is not in the bound source inventory')
            check_file(pin['path'], pin['sha256'])
            need(Path(pin['path']).stat().st_size == pin['bytes'], 'Repair evidence size differs')
        original = Path(repair['original_source']['path']).read_bytes()
        need(review['status'] == 'SOURCE_ONLY_PASS' and
             review['source']['sha256'] == repair['original_source']['sha256'] and
             TARGET_SPEC['source_review'] == repair['original_review'],
             'Original source/review history differs')
        need(original.count(b"  by_contra hnone\\n") == 1 and
             original.count(b"    by_contra hne\\n") == 1, 'Original tactic sites differ')
        expected = original.replace(b"  by_contra hnone\\n",
            b"  apply Classical.byContradiction\\n  intro hnone\\n").replace(
            b"    by_contra hne\\n", b"    apply Classical.byContradiction\\n    intro hne\\n")
        need(Path(assembly['source']).read_bytes() == expected and
             hashlib.sha256(expected).hexdigest() == SOURCE_SHA,
             'Prospective source is not the exact two-site tactic expansion')
        record, delta = read(repair['record']['path']), read(repair['review']['path'])
        need(record['changed_sites'] == 2 and record['original_source']['sha256'] == repair['original_source']['sha256'] and
             record['repaired_source']['sha256'] == SOURCE_SHA and
             record['patch']['sha256'] == repair['patch']['sha256'],
             'Prospective source repair record differs')
        need(delta['status'] == 'PASS_SOURCE_REPAIR_REVIEW_NATIVE_PENDING' and
             delta['original_source_sha256'] == repair['original_source']['sha256'] and
             delta['repaired_source_sha256'] == SOURCE_SHA and
             delta['original_source_review_sha256'] == repair['original_review']['sha256'] and
             delta['patch_sha256'] == repair['patch']['sha256'] and
             delta['repair_manifest_sha256'] == repair['record']['sha256'] and
             delta['unchanged_theorem_headers'] == delta['unchanged_imported_explicit_type_audits'] == 3 and
             delta['actual_old_or_new_forced3_compile_attempt'] is False,
             'Independent prospective source repair review differs')
'''
products={}
for key in ["physical","forced"]:
 target=spec["targets"][key];out=BASE/key
 text=prior[key+"/gate.py"].decode()
 oldhash=json.loads(prior["consumer_spec.json"])
 oldspecsha=digest(prior["consumer_spec.json"])
 text=text.replace("SPEC_SHA = "+repr(oldspecsha),"SPEC_SHA = "+repr(spec_pin["sha256"]))
 text=text.replace("SPEC_BYTES = "+str(len(prior["consumer_spec.json"])),"SPEC_BYTES = "+str(spec_pin["bytes"]))
 if key=="forced":
  assert text.count("SOURCE_SHA = "+repr(OLD))==1
  text=text.replace("SOURCE_SHA = "+repr(OLD),"SOURCE_SHA = "+repr(NEW))
  assert text.count(old_function)==1;text=text.replace(old_function,new_function)
 ast.parse(text)
 replace(out/"gate.py",text.encode())
 assembly=json.loads(prior[key+"/source_manifest.json"])
 assembly.update(source=target["source"]["path"],source_sha256=target["source"]["sha256"],
                 bound_files=spec["common_bound_files"]+[spec_pin]+target["bound_files"])
 replace(out/"source_manifest.json",data(assembly));ap=pin(out/"source_manifest.json")
 endpoints=json.loads(prior[key+"/endpoints.json"]);endpoints.update(source_sha256=target["source"]["sha256"],assembly_sha256=ap["sha256"])
 replace(out/"endpoints.json",data(endpoints));ep=pin(out/"endpoints.json")
 inputs=json.loads(prior[key+"/input_manifest.json"])
 inputs["target"].update(source=target["source"]["path"],source_sha256=target["source"]["sha256"])
 inputs["assembly_manifest"]["sha256"]=ap["sha256"];inputs["endpoint_manifest"]["sha256"]=ep["sha256"]
 replace(out/"input_manifest.json",data(inputs));ip=pin(out/"input_manifest.json")
 binding=json.loads(prior[key+"/activation_binding.json"])
 binding.update(source_sha256=target["source"]["sha256"],controller_sha256=pin(out/"gate.py")["sha256"],
                input_manifest_sha256=ip["sha256"],assembly_sha256=ap["sha256"],endpoint_manifest_sha256=ep["sha256"])
 replace(out/"activation_binding.json",data(binding));bp=pin(out/"activation_binding.json")
 request=json.loads(prior[key+"/review_request.json"])
 request.update({k:binding[k] for k in ["source_sha256","controller_sha256","input_manifest_sha256","assembly_sha256","endpoint_manifest_sha256"]})
 request["activation_binding"]=bp
 replace(out/"review_request.json",data(request))
 compile_source=Path(inputs["target"]["compile_source"])
 oldsource=Path(original_target["source"]["path"]).read_bytes()
 if key=="forced":
  assert compile_source.read_bytes() in [oldsource,source_path.read_bytes()]
  compile_source.write_bytes(source_path.read_bytes())
 products[key]={"controller":pin(out/"gate.py"),"input":ip,"source_manifest":ap,"endpoints":ep,"activation":bp,"request":pin(out/"review_request.json")}
 diff="".join(difflib.unified_diff(prior[key+"/gate.py"].decode().splitlines(keepends=True),text.splitlines(keepends=True),fromfile="original/"+key+"/gate.py",tofile="rebound/"+key+"/gate.py"))
 fresh(OUT/(key+"_binding_delta.diff"),diff.encode())
engine=(BASE/"reference/reviewed_depth2_engine.py.txt").read_text()
def funcs(s):return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
original_functions=funcs(engine);comparison=json.loads(prior["stage_engine_comparison.json"])
for key in ["physical","forced"]:
 f=funcs((BASE/key/"gate.py").read_text());r=comparison["targets"][key]
 for name in r["critical_functions_byte_identical"]:assert f[name]==original_functions[name],name
 r["controller"]=pin(BASE/key/"gate.py")
 r["critical_function_sha256"]={n:digest(f[n].encode()) for n in r["critical_functions_byte_identical"]}
 r["unchanged_functions"]=[n for n in original_functions if n in f and f[n]==original_functions[n]]
 r["unchanged_function_count"]=len(r["unchanged_functions"])
replace(BASE/"stage_engine_comparison.json",data(comparison))
result={"schema":"p196-future5-prospective-forced-source-rebinding-v1","status":"REBOUND_PENDING_INDEPENDENT_CONTROLLER_REVIEW","original_controls":history["archive"],"new_spec":spec_pin,"forced_source_repair":repair,"products":products,"critical_native_functions_identical":22,"physical_source_changed":False,"forced_changed_proof_sites":2,"old_pairs_changed":0,"typed_audit_bytes_changed":0,"native_processes_launched":0,"compiler_failure_claimed":False}
fresh(OUT/"rebinding.json",data(result));print(json.dumps({"status":result["status"],"spec":spec_pin,"controllers":{k:v["controller"] for k,v in products.items()},"rebinding":pin(OUT/"rebinding.json")}))
