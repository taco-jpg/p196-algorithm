import ast, hashlib, json, sys, types
from pathlib import Path

root = Path(__file__).resolve().parent
data = json.loads((root / "AUTHOR_PYTHON_INPUT.json").read_text())
checks = []
def require(label, condition):
    if not condition:
        raise AssertionError(label)
    checks.append(label)
def real_pin(raw):
    if isinstance(raw, str):
        raw = raw.encode("utf-8")
    return {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}
def functions(text):
    tree = ast.parse(text)
    return {n.name:ast.get_source_segment(text,n) for n in ast.walk(tree)
            if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
current = data["python"]
baseline = data["baseline_python"]
protected = []
for name,text in current.items():
    tree = ast.parse(text,filename=name)
    require("Actual Python AST parses: " + name,True)
    if name in baseline:
        old,new = functions(baseline[name]),functions(text)
        require("Inherited function names retained: " + name,set(old)==set(new))
        allowed = set(data["allowed_function_changes"].get(name,[]))
        for fname in old:
            if fname not in allowed:
                require("Exact protected function: " + name + "::" + fname,old[fname]==new[fname])
                protected.append(name+"::"+fname)
for name in ("successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","accepted_context_binding.py","save_job_outcomes.py"):
    require("Whole unchanged original component: " + name,current[name]==baseline[name])
start='            records.append(h.run_stage("compile",'
end='            axioms = h.parse_axioms'
def span(s):
    return s[s.index(start):s.index(end)]
require("Exact 686-byte native three-stage dispatch",span(current["physical_four_gate.py"])==span(baseline["physical_four_gate.py"]) and len(span(current["physical_four_gate.py"]).encode())==686)
require("Exact 2118-byte original stage engine",functions(current["successor_gate.py"])["run_stage"]==functions(baseline["successor_gate.py"])["run_stage"] and len((functions(current["successor_gate.py"])["run_stage"]+"\n").encode())==2118)
require("No unresolved admission stub remains","PENDING_ACTUAL_ROOT_PHYSICAL4_R2_PREFIX1_ADMISSION" not in current["physical4_prefix_binding.py"])
prefix_tree=ast.parse(current["physical4_prefix_binding.py"])
require("Prefix adapter has no process/network imports",all(not isinstance(n,(ast.Import,ast.ImportFrom)) or (isinstance(n,ast.Import) and all(x.name in {"hashlib","json"} for x in n.names)) for n in prefix_tree.body))
require("Prefix adapter contains no dynamic-code calls",all(not isinstance(n,ast.Call) or not (isinstance(n.func,ast.Name) and n.func.id in {"eval","exec","compile","open","__import__"}) for n in ast.walk(prefix_tree)))

# Only data-validation modules are loaded. Native entry points and control drivers are never called.
def data_module(name, filename):
    module=types.ModuleType(name)
    module.__file__=filename
    sys.modules[name]=module
    exec(compile(current[filename],filename,"exec"),module.__dict__)
    return module
engine=data_module("suffix_author_engine","successor_gate.py")
policy=data_module("suffix_author_policy","lean_source.py")
source_adapter=data_module("suffix_author_source","source_authority_binding.py")
old_adapter=data_module("suffix_author_old","accepted_context_binding.py")
prefix_adapter=data_module("suffix_author_prefix","physical4_prefix_binding.py")
require("Imported engine starts with zero native processes",engine.NATIVE_PROCESSES==0)
def forbidden(*args,**kwargs):
    raise AssertionError("A native/process/network path was invoked by a data-only author check")
engine.run_stage=forbidden
engine.subprocess.run=forbidden
engine.subprocess.Popen=forbidden

payload={name:raw.encode("utf-8") for name,raw in data["validation_files"].items()}
spec=json.loads(payload["input.json"])
sources=json.loads(payload["SOURCE_AUTHORITIES.json"])
old=json.loads(payload["ACCEPTED_CONTEXTS.json"])
prefix=json.loads(payload["ACCEPTED_PREFIX.json"])
source_receipt=source_adapter.validate_sources(sources,payload,spec["modules"],spec["source_origins"],engine,policy)
require("All three source contracts and actual three independent reviews pass",source_receipt==data["model"]["source_receipt"])
old_sources={name:raw.encode("utf-8") for name,raw in data["old_source_bodies"].items()}
context_receipt=old_adapter.validate_contexts(old,{path:payload[path] for path in old["evidence"]},old_sources,engine.parse_axioms)
require("Original old3 data contexts reproduce exactly",context_receipt==data["model"]["accepted_context_receipt"])

# This is explicitly a descriptor fixture for immutable binary objects/trace.
# It never represents actual object bytes and cannot be passed to a compiler.
class DescriptorFixture:
    def __init__(self,name,identity):
        self.name=name
        self.identity={key:identity[key] for key in ("bytes","sha256","git_blob")}
fixtures=[]
def fixture(name,identity):
    value=DescriptorFixture(name,identity)
    fixtures.append({"name":name,"pin":value.identity,"actual_body_read":False})
    return value
def fixture_pin(value):
    if isinstance(value,DescriptorFixture):
        return value.identity
    return real_pin(value)
old_adapter.pin=fixture_pin
prefix_adapter.pin=fixture_pin
materials={}
for name in old["semantic_order"]:
    material={}
    for suffix,descriptor in old["materials"][name]["material"].items():
        material[suffix]=old_sources[name] if suffix==".lean" else fixture(name+suffix,descriptor)
    materials[name]=material
copy_receipt=old_adapter.make_copy_receipt(old,context_receipt,materials)
require("Old3 copy descriptor projection matches unchanged hosted receipt",copy_receipt==data["model"]["copy_receipt_projection"])
prefix_materials={}
for item in prefix["modules"]:
    prefix_materials[item["module"]]={".lean":data["prefix_source_bodies"][item["module"]].encode("utf-8"),".olean":fixture(item["module"]+".olean",item["object"])}
prefix_receipt=prefix_adapter.validate_prefix(prefix,{path:payload[path] for path in prefix_adapter.required_files(prefix)},prefix_materials,old,context_receipt,engine.parse_axioms)
prefix_copy=prefix_adapter.make_copy_receipt(prefix,prefix_receipt,prefix_materials)
require("Actual Root prefix1 admission and all original source/context/stages validate",prefix_receipt==data["model"]["prefix_validation"])
require("Prefix1 exact copy descriptor projection matches",prefix_copy==data["model"]["prefix_copy"])
require("Binary fixture was not installed in current emitted code","DescriptorFixture" not in current["physical4_prefix_binding.py"] and "DescriptorFixture" not in current["accepted_context_binding.py"])
require("Actual old4 dependency union",spec["dependencies"]=={**old["dependencies"],**prefix["dependencies"]})
all_sources={**old_sources,**{n:r.encode("utf-8") for n,r in data["prefix_source_bodies"].items()}}
for row in spec["modules"]:
    all_sources[row["module"]]=payload["sources/"+row["module"].split(".")[-1]+".lean.txt"]
todo=[row["module"] for row in spec["modules"]]
closure=set()
while todo:
    name=todo.pop()
    if name in closure:
        continue
    require("Actual closure source exists: "+name,name in all_sources)
    closure.add(name)
    todo.extend(x for x in policy.imports(all_sources[name].decode()) if x.startswith("P196."))
require("Actual exact seven-module closure",closure==set(all_sources) and len(closure)==7)

staged={}
def add_stage(name,raw):
    require("Unique actual prepared member: "+name,name not in staged)
    identity=fixture_pin(raw)
    staged[name]={key:identity[key] for key in ("bytes","sha256")}
for name in ("physical_four_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","accepted_context_binding.py","source_authority_binding.py","physical4_prefix_binding.py"):
    add_stage(name,current[name].encode("utf-8"))
for name in old["semantic_order"]:
    for suffix in (".lean",".olean",".trace"):
        if suffix in materials[name]:
            add_stage("work/"+name.replace(".","/")+suffix,materials[name][suffix])
for item in prefix["modules"]:
    for suffix in (".lean",".olean"):
        add_stage("work/"+item["module"].replace(".","/")+suffix,prefix_materials[item["module"]][suffix])
for row in spec["modules"]:
    add_stage("work/"+row["module"].replace(".","/")+".lean",payload["sources/"+row["module"].split(".")[-1]+".lean.txt"])
    add_stage(row["audit_path"],payload[row["audit_path"]])
for name in sorted(source_adapter.required_files(sources)):
    if not name.startswith(("sources/","audits/")):
        add_stage("provenance/"+name,payload[name])
for name in sorted(old["evidence"]):
    add_stage("provenance/"+name,payload[name])
for name in sorted(prefix_adapter.required_files(prefix)):
    add_stage("provenance/"+name,payload[name])
for name in ("input.json","ACCEPTED_CONTEXTS.json","ACCEPTED_PREFIX.json"):
    add_stage("provenance/"+name,payload[name])
for name,value in (("ACCEPTED_CONTEXT_VALIDATION.json",context_receipt),("ACCEPTED_IMPORT_COPY_RECEIPT.json",copy_receipt),("PHYSICAL4_PREFIX_VALIDATION.json",prefix_receipt),("PHYSICAL4_PREFIX_COPY_RECEIPT.json",prefix_copy),("SOURCE_VALIDATION.json",source_receipt)):
    add_stage("provenance/"+name,(json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode("utf-8"))
require("All actual prepared member pins reproduce JavaScript projection",staged==data["model"]["staged"])
ordered={name:staged[name] for name in sorted(staged,key=lambda value:Path(value))}
require("Python Path component ordering matches current JavaScript projection",list(ordered)==list(data["model"]["control"]["files"]))
control=dict(schema="p196-r91-physical-four-suffix-three-control-v1",status=spec["status"],
    modules=spec["modules"],dependencies=spec["dependencies"],accepted_imports=spec["accepted_imports"],
    source_authorities=spec["source_authorities"],accepted_prefix=spec["accepted_prefix"],
    toolchain=spec["toolchain"],checker_commit=spec["checker_commit"],runtime=spec["runtime"],
    source_origins=spec["source_origins"],dependency_compilations=0,dependency_replays=0,files=ordered)
prepared=json.dumps(control,ensure_ascii=False,indent=2)+"\n"
require("Actual Python serialization exactly reproduces prepared control",prepared==data["model"]["raw"])
require("Data-validation engine never executed native",engine.NATIVE_PROCESSES==0)
report={"schema":"p196-physical4-suffix3-author-real-python-data-check-v1","status":"PASS_AST_SOURCE_ORIGINAL_CONTEXT_PREFIX_ADMISSION_AND_CONTROL_SERIALIZATION",
    "check_count":len(checks),"checks":checks,"protected_function_count":len(protected),"protected_functions":protected,
    "prepared_control":real_pin(prepared),"input":real_pin((root/"AUTHOR_PYTHON_INPUT.json").read_bytes()),
    "binary_descriptor_fixtures":fixtures,
    "qualification":"Actual source/evidence/Root admission bytes were validated. Immutable object/trace bodies were not read or fabricated; only explicit descriptor fixtures were used in this isolated author model. Hosted pin() and real fetch/copy code are unchanged and must validate real bytes before native execution.",
    "native_executions":0,"provider_original_acquisitions":0,"ref_mutations":0,
    "data_validation_modules_invoked":["source_authority_binding","accepted_context_binding","physical4_prefix_binding"],
    "controller_main_invoked":False,"runtime_or_native_helper_invoked":False}
(root/"AUTHOR_PYTHON_REPORT.json").write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n")
print(json.dumps({"status":report["status"],"checks":len(checks),"protected_functions":len(protected),"prepared_control":report["prepared_control"],"binary_fixtures":len(fixtures)}))
