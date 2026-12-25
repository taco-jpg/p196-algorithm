import ast, hashlib, json
from pathlib import Path
root=Path(__file__).resolve().parent
names=("operations_support.py","prepare.py","launch.py","intake_preparation.py")
checks=[]
def need(ok,label):
    checks.append({"check":label,"pass":bool(ok)})
    if not ok: raise ValueError(label)
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
trees={}
unchanged={}
for name in names:
    new=(root/name).read_text()
    old=(root/"history/accepted_strengthened"/name).read_text()
    trees[name]=ast.parse(new,filename=name)
    a={n.name:n for n in ast.parse(old).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    b={n.name:n for n in trees[name].body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    unchanged[name]=[k for k in a if k in b and ast.dump(a[k],include_attributes=False)==ast.dump(b[k],include_attributes=False)]
    need(not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in {"eval","exec","compile"} for n in ast.walk(trees[name])),name+": no dynamic target-code evaluation")
support_hash=digest(root/"operations_support.py")
for name in names[1:]:
    assigned={n.targets[0].id:ast.literal_eval(n.value) for n in trees[name].body
      if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=="OPERATIONS_SUPPORT_SHA256"}
    need(assigned=={"OPERATIONS_SUPPORT_SHA256":support_hash},name+": exact current helper digest")
manifest=json.loads((root/"manifest.json").read_bytes())
need(manifest["prepare_source_sha256"]==digest(root/"prepare.py"),"current preparation digest")
need(len(manifest["files"])==414 and len({r["path"] for r in manifest["files"]})==414,"414 unique source identities")
need(manifest["source_groups"]==55,"55 source groups")
need(manifest["resources_proposed"]=={"memory_mib":6144,"solve_seconds":1500,"storage_reserve_mib":512,"total_seconds":1800},"original resources unchanged")
review=json.loads((root/"operations_context_review.json").read_bytes())
need(review["status"]=="PASS_ACTUAL_TRANSITION_IMAGE_NATIVE_OPERATIONS_CONTEXT","actual accepted context")
need(digest(root/"operations_context_review.json")==manifest["operations_context_review_sha256"],"raw actual context-review digest")
for kind in ("prepare","construct"):
    body=(root/"workflow_drafts"/("research-41ada-direct36-transition-image-"+kind+".yml")).read_text()
    need("            reproduction/actual196_direct36_strengthened_profile_41ada\n            reproduction/actual196_direct36_transition_image_41ada\n" in body,kind+": accepted parent sibling and new package retained")
    need("if: github.run_attempt == 1" in body,kind+": original first-attempt boundary")
    need("cancel-in-progress: false" in body,kind+": original cancellation boundary")
    need("research/41ada-actual196-direct36-transition-image" in body,kind+": genuinely new branch")
    need("python-version: '3.12'" in body,kind+": inherited Python selection")
report={"schema":"p196-transition-image-native-operations-static-source-check-v1",
 "status":"PASS_STATIC_SYNTAX_AND_CURRENT_DIGEST_BINDINGS",
 "checks":checks,"check_count":len(checks),"unchanged_function_or_class_ASTs":unchanged,
 "AST_parsed_source_files":len(names),"subject_modules_imported":0,"subject_functions_called":0,
 "proof_calls":0,"guard_calls":0,"control_calls":0,"native_queries":0}
output=root/"syntax_and_literal_checks.json"
with output.open("x") as f: json.dump(report,f,indent=2);f.write("\n")
print(json.dumps({"status":report["status"],"checks":len(checks),"unchanged_blocks":sum(map(len,unchanged.values())),"report_sha256":digest(output)}))
