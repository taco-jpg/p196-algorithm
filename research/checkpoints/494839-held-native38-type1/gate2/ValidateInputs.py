#!/usr/bin/env python3
"""Parse a fixed held-object controller and evaluate only its exact pure validation functions."""
import ast, base64, hashlib, json, os, sys, tempfile, traceback, types, urllib.request
from pathlib import Path

INPUT_PIN={"git_blob":"2f04a9fae89f1d07cf1fdeca25c9e254a75ee01b","bytes":22109,"sha256":"5e2ec9222a1a9c5e027e55e6d4d50a7b27aa00f27326775e57e25ce0f75c522c"}
REPO="taco-jpg/p196-algorithm"
FORBIDDEN_NAMES={"main","activation_guard","restore_qualified","install_runtime","import_type_audit",
    "preserve_current_evidence","publish_blob","write_api","emit_cloud_files","request","download",
    "api_json","content_at","__import__","eval","exec","compile","subprocess","urllib","shutil","signal","resource"}
REQUIRED_FUNCTIONS=["require","sha","blobsha","check","save","strings","imports_of","audits",
    "identity","select_path","validate_held_subject","validate_inputs"]
REQUIRED_CONSTANTS=["REPO","WORKFLOW_PATH","CHECKPOINT_ROOT","ACTIVATION_PATH","MANIFEST_PIN",
    "EXPECTED_COUNTS","CURRENT_CONSUMED_COUNT","EXPECTED_RUNTIME","OFFICIAL_SDK_MODULES"]

def pin(raw):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
        "bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}

def require(value,message):
    if not value: raise RuntimeError(message)

def acquire(expected):
    require(set(expected)=={"git_blob","bytes","sha256"},"Complete immutable pin")
    require(isinstance(expected["bytes"],int) and 0<=expected["bytes"]<=4*1024*1024,"Bounded single validation document")
    url="https://api.github.com/repos/"+REPO+"/git/blobs/"+expected["git_blob"]
    headers={"Accept":"application/vnd.github+json","User-Agent":"p196-held-native38-type1-validation"}
    token=os.environ.get("GITHUB_TOKEN","")
    if token: headers["Authorization"]="Bearer "+token
    req=urllib.request.Request(url,headers=headers)
    maximum=4*((expected["bytes"]+2)//3)+1048576
    with urllib.request.urlopen(req,timeout=120) as response:
        docraw=response.read(maximum+1)
    require(len(docraw)<=maximum,"Bounded immutable Git response")
    doc=json.loads(docraw)
    require(doc["sha"]==expected["git_blob"] and doc["size"]==expected["bytes"] and doc["encoding"]=="base64",
        "Exact immutable Git metadata")
    raw=base64.b64decode("".join(doc["content"].split()),validate=True)
    require(pin(raw)==expected,"Whole immutable bytes match every identity")
    return raw

def main():
    checks=[];findings=[];trace=[];verified=[];cache={};visited=set();get_calls=[];output_pins=[]
    input_raw=Path(os.environ["P196_VALIDATION_INPUT"]).read_bytes()
    require(pin(input_raw)==INPUT_PIN,"Exact pinned gate input")
    spec=json.loads(input_raw)
    def demand(value,message):
        checks.append({"id":len(checks)+1,"ok":bool(value),"message":message})
        if not value: raise RuntimeError(message)
    result={"schema":"P196_HELD_NATIVE38_TYPE1_EXACT_PYTHON_VALIDATION_RESULT_V1",
        "status":"FAIL","input":INPUT_PIN,"controller":spec.get("controller"),"manifest":spec.get("manifest"),
        "controller_main_invocations":0,"source_compiler_invocations":0,"type_compiler_invocations":0,
        "provider_restores":0,"runtime_installs":0,"observer_invocations":0,"adopter_invocations":0,
        "original_endpoint_requests":0,"ref_mutations":0,"checks":checks,"findings":findings,
        "whole_documents":verified,"require_evaluations":trace}
    try:
        demand(spec["schema"]=="P196_HELD_NATIVE38_TYPE1_EXACT_VALIDATE_INPUTS_GATE_V1","Exact data-only gate schema")
        demand(spec["selected_functions"]==REQUIRED_FUNCTIONS and spec["selected_constants"]==REQUIRED_CONSTANTS,
            "Fixed minimal pure validation function and constant boundary")
        demand(spec["catalog_count"]==len(spec["catalog"])==61 and
            spec["catalog_bytes"]==sum(r["pin"]["bytes"] for r in spec["catalog"])==6935853,
            "Exact whole-document catalog")
        demand(len({r["pin"]["git_blob"] for r in spec["catalog"]})==61,"Unique immutable catalog identities")
        pins={r["pin"]["git_blob"]:r["pin"] for r in spec["catalog"]}
        for row in spec["catalog"]:
            raw=acquire(row["pin"])
            cache[row["pin"]["git_blob"]]=raw
            verified.append({"pin":row["pin"],"roles":row["roles"],"whole_byte_verified":True})
        demand(spec["controller"]["git_blob"] in cache and spec["manifest"]["git_blob"] in cache,
            "Frozen controller and manifest are whole verified")
        controller=cache[spec["controller"]["git_blob"]]
        tree=ast.parse(controller,filename="CONTROLLER.py",mode="exec")
        compile(tree,"CONTROLLER.py","exec")
        demand(True,"Complete exact controller parses and compiles without execution")
        definitions={n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
        demand(len(definitions)==len([n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))]),
            "Unique top-level function definitions")
        selected=[]
        for name in REQUIRED_FUNCTIONS:
            n=definitions[name]
            demand(isinstance(n,ast.FunctionDef) and not n.decorator_list and not n.args.defaults and
                not n.args.kw_defaults and n.returns is None,"Literal undecorated function "+name)
            bad=[x.id for x in ast.walk(n) if isinstance(x,ast.Name) and x.id in FORBIDDEN_NAMES]
            demand(not bad,"No forbidden native, network, publication or dynamic-execution reference in "+name)
            demand(not any(isinstance(x,(ast.Import,ast.ImportFrom)) for x in ast.walk(n)),
                "No imported capability inside "+name)
            selected.append(n)
        assigns={}
        for n in tree.body:
            if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
                assigns[n.targets[0].id]=n
        constants=[]
        for name in REQUIRED_CONSTANTS:
            n=assigns[name]
            if name=="EXPECTED_RUNTIME":
                demand(isinstance(n.value,ast.Call) and isinstance(n.value.func,ast.Attribute) and
                    isinstance(n.value.func.value,ast.Name) and n.value.func.value.id=="json" and
                    n.value.func.attr=="loads" and len(n.value.args)==1 and not n.value.keywords and
                    isinstance(n.value.args[0],ast.Constant) and isinstance(n.value.args[0].value,str),
                    "Runtime constant is only literal JSON decoding")
                json.loads(n.value.args[0].value)
            elif name=="ACTIVATION_PATH":
                demand(isinstance(n.value,ast.BinOp) and isinstance(n.value.op,ast.Add) and
                    isinstance(n.value.left,ast.Name) and n.value.left.id=="CHECKPOINT_ROOT" and
                    isinstance(n.value.right,ast.Constant) and n.value.right.value=="/ACTIVATE.json",
                    "Activation path is exactly the selected checkpoint root plus literal suffix")
            else:
                ast.literal_eval(n.value)
            constants.append(n)
        sites=sorted({n.lineno for f in selected for n in ast.walk(f)
            if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=="require"})
        allowed_builtins={name:getattr(__builtins__,name) for name in
            ("RuntimeError","ValueError","TypeError","isinstance","len","str","int","bytes","dict",
             "list","tuple","set","bool","sum","all","any","sorted","enumerate","range","min","max")}
        env={"__builtins__":allowed_builtins,"__name__":"P196_VALIDATION_ONLY",
            "json":json,"hashlib":hashlib,"re":__import__("re"),"os":types.SimpleNamespace(fsync=os.fsync),
            "Path":Path,"CURRENT_MANIFEST":None}
        with tempfile.TemporaryDirectory(prefix="p196-held38-input-validation-") as folder:
            out=Path(folder)/"validation_outputs";out.mkdir()
            env["OUT"]=out
            module=ast.Module(body=constants+selected,type_ignores=[])
            exec(compile(module,"CONTROLLER.py","exec"),env)
            original_require=env["require"]
            def tracked_require(value,message):
                line=sys._getframe(1).f_lineno
                visited.add(line)
                trace.append({"id":len(trace)+1,"line":line,"ok":bool(value),"message":message})
                return original_require(value,message)
            env["require"]=tracked_require
            def cached_blob(expected):
                identity=expected["git_blob"]
                require(identity in cache and pins[identity]==expected,"Exact cached immutable document; no fallback")
                get_calls.append(expected)
                return env["check"](cache[identity],expected,"Whole cached validation input")
            env["get_blob"]=cached_blob
            demand(env["MANIFEST_PIN"]==spec["manifest"],"Exact executed validation manifest pin")
            actual_manifest,providers=env["validate_inputs"]()
            demand(env["CURRENT_MANIFEST"]==actual_manifest,"Complete validate_inputs returned and set verified manifest")
            demand(actual_manifest["counts"]==spec["expected_counts"] and
                actual_manifest["current_authority"]==spec["current_authority"],"Exact verified counts and actual203 authority")
            demand(len(providers)==42 and sum(p["object"]["bytes"] for p in providers)==38886464 and
                len(actual_manifest["subjects"])==2,"Exact returned dependency and held-subject partition")
            demand(not (set(sites)-visited),"Every extracted require site was reached")
            for path in sorted(out.rglob("*")):
                if path.is_file():
                    output_pins.append({"path":str(path.relative_to(out)),"pin":pin(path.read_bytes())})
            demand({r["path"] for r in output_pins}=={"MANIFEST.json","HELD_SOURCE_AUTHORITY.json","INPUTS_VERIFIED.json"},
                "Only validation data outputs were written")
        result["status"]="PASS"
        result["returned"]={"providers":len(providers),"provider_object_bytes":38886464,"held_subjects":2,
            "current_authority":spec["current_authority"],"source_entries":0,"type_entries":0}
        result["require_site_count"]=len(sites)
        result["visited_require_sites"]=sorted(visited)
        result["unvisited_require_sites"]=sorted(set(sites)-visited)
    except Exception as exc:
        findings.append({"type":type(exc).__name__,"message":str(exc),"traceback":traceback.format_exc()})
    result["comparisons"]=len(checks)+len(trace)
    result["whole_document_count"]=len(verified)
    result["whole_document_bytes"]=sum(r["pin"]["bytes"] for r in verified)
    result["cached_blob_calls"]=len(get_calls)
    result["validation_output_pins"]=output_pins
    result["qualification"]="Only complete controller syntax and the extracted exact validation functions executed. No controller main, Lean, source/type compiler, provider restore, runtime install, observer, adopter, original run/log endpoint, Git write or ref action occurred."
    raw=(json.dumps(result,indent=2,sort_keys=True)+"\n").encode("utf-8")
    path=Path(os.environ["RUNNER_TEMP"])/"P196_HELD38_TYPE_VALIDATION_RESULT.json";path.write_bytes(raw)
    envelope={"pin":pin(raw),"encoding":"base64","content":base64.b64encode(raw).decode("ascii")}
    print("P196_HELD_NATIVE38_TYPE1_VALIDATION_RESULT "+json.dumps(envelope,sort_keys=True),flush=True)
    return 0 if result["status"]=="PASS" else 1

if __name__=="__main__":
    sys.exit(main())
