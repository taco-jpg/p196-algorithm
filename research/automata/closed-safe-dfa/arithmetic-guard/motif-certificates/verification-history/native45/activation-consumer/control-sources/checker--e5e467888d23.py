#!/usr/bin/env python3
"""Pinned offline activation-consumer test; never executes a controller module, main, or Lean."""
import ast, hashlib, json, pathlib, sys, tempfile, types
FUNCTIONS=("require","sha","blobsha","identity","check","activation_guard")
CALLS=set(FUNCTIONS)|{"RuntimeError","len","str","int","Path","content_at","api_json","get_blob","save"}
METHODS={"sha256","sha1","hexdigest","encode","get","loads","read_bytes"}
CHECKS=[]
def identity(raw):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}
def need(value,label):
    CHECKS.append({"label":label,"pass":bool(value)})
    if not value: raise AssertionError(label)
def encode(obj):
    return (json.dumps(obj,ensure_ascii=False,sort_keys=True,indent=2)+"\n").encode("utf-8")
def function(text,name):
    a=text.index("\ndef "+name+"(")+1
    b=text.find("\ndef ",a)
    return text[a:] if b<0 else text[a:b]
def extract(text,pins):
    tree=ast.parse(text,filename="CONTROLLER.py",mode="exec")
    compile(tree,"CONTROLLER.py","exec",dont_inherit=True)
    need(set(pins)==set(FUNCTIONS),"Exactly six pinned selected functions")
    selected=[]
    definitions={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
    for name in FUNCTIONS:
        need(identity(function(text,name).encode())==pins[name],"Exact selected function "+name)
        node=definitions[name]
        need(not node.decorator_list and not node.args.defaults and not node.args.kw_defaults,"No definition-time execution "+name)
        for call in (n for n in ast.walk(node) if isinstance(n,ast.Call)):
            if isinstance(call.func,ast.Name): need(call.func.id in CALLS,"Allowed function "+call.func.id)
            elif isinstance(call.func,ast.Attribute): need(call.func.attr in METHODS,"Allowed method "+call.func.attr)
            else: need(False,"No indirect selected call")
        selected.append(node)
    selected_code=compile(ast.fix_missing_locations(ast.Module(body=selected,type_ignores=[])),"ACTIVATION_CONSUMER_ONLY.py","exec",dont_inherit=True)
    return tree,selected_code
def constant(tree,name):
    rows=[n for n in tree.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id==name]
    need(len(rows)==1,"Unique constant "+name)
    return ast.literal_eval(rows[0].value)
def case(name,d,code,tree,current,mutation=None):
    controller=d["controller" if current else "prior_controller"]
    workflow=d["workflow" if current else "prior_workflow"]
    peer_raw=d["peer" if current else "prior_peer"]
    release_raw=d["release" if current else "prior_release"]
    activation_raw=d["activation_fixture" if current else "prior_activation"]
    peer,release,activation=map(json.loads,(peer_raw,release_raw,activation_raw))
    context=json.loads(d["fixture_context"]) if current else json.loads(d["zero44"])["origin"]
    if mutation=="old_peer_status": peer["status"]="DISTINCT_STATIC_REVIEW_CLOSED_PENDING_DATA_ONLY_PYTHON_GATE"
    elif mutation=="wrong_peer_controller": peer["subject"]["controller"]=identity(d["prior_controller"])
    elif mutation=="peer_findings": peer["findings"]=["TEST_ONLY_NEGATIVE_FINDING"]
    elif mutation=="wrong_release_status": release["status"]="TEST_ONLY_UNRELEASED"
    elif mutation=="wrong_release_manifest": release["manifest"]=identity(d["prior_controller"])
    elif mutation=="wrong_activation_manifest": activation["manifest"]=identity(d["prior_controller"])
    elif mutation is not None: raise AssertionError("Unknown mutation")
    if mutation:
        if mutation in ("old_peer_status","wrong_peer_controller","peer_findings"):
            peer_raw=encode(peer);release["peer"]=identity(peer_raw);activation["peer"]=identity(peer_raw)
        release_raw=encode(release);activation["release"]=identity(release_raw);activation_raw=encode(activation)
    root=constant(tree,"EXECUTION_CHECKPOINT_ROOT")
    workflow_path=constant(tree,"EXECUTION_WORKFLOW_PATH")
    activation_path=root+"/ACTIVATE.json"
    stage,head=activation["stage_commit"],context["head"]
    content={(activation_path,head):activation_raw,(root+"/CONTROLLER.py",stage):controller,
             (root+"/MANIFEST.json",stage):d["manifest"],(workflow_path,stage):workflow}
    blobs={identity(peer_raw)["git_blob"]:peer_raw,identity(release_raw)["git_blob"]:release_raw}
    commit={"parents":[{"sha":stage}],"files":[{"filename":activation_path,"status":"added","sha":identity(activation_raw)["git_blob"]}]}
    calls,outputs,predicates=[],{},[]
    def content_at(path,ref):
        calls.append({"kind":"offline_content","path":path,"ref":ref})
        if (path,ref) not in content: raise AssertionError("Unexpected content request")
        return content[(path,ref)]
    def api_json(path):
        calls.append({"kind":"offline_commit","path":path})
        if path!="/repos/taco-jpg/p196-algorithm/commits/"+head: raise AssertionError("Unexpected commit request")
        return json.loads(json.dumps(commit))
    def get_blob(pin):
        calls.append({"kind":"offline_blob","pin":pin})
        raw=blobs[pin["git_blob"]]
        if identity(raw)!=pin: raise AssertionError("Offline blob pin mismatch")
        return raw
    def save(path,obj):
        key=pathlib.Path(path).name
        if key not in ("ACTIVATE.json","ACTIVATION_CUSTODY.json") or key in outputs: raise AssertionError("Unexpected offline save")
        outputs[key]=json.loads(json.dumps(obj))
    with tempfile.TemporaryDirectory(prefix="native45-consumer-") as temp:
        controller_path=pathlib.Path(temp)/"CONTROLLER.py";controller_path.write_bytes(controller)
        env={"GITHUB_REPOSITORY":"taco-jpg/p196-algorithm","GITHUB_EVENT_NAME":"push","GITHUB_REF":"refs/heads/main",
             "GITHUB_RUN_ATTEMPT":"1","GITHUB_RUN_NUMBER":"1","GITHUB_SHA":head,"GITHUB_RUN_ID":str(context.get("run",1))}
        ns={"__builtins__":{"RuntimeError":RuntimeError,"len":len,"str":str,"int":int},"__file__":str(controller_path),
            "hashlib":hashlib,"json":json,"os":types.SimpleNamespace(environ=env),"Path":pathlib.Path,
            "REPO":"taco-jpg/p196-algorithm","MANIFEST_PIN":identity(d["manifest"]),
            "EXECUTION_CHECKPOINT_ROOT":root,"EXECUTION_WORKFLOW_PATH":workflow_path,"EXECUTION_ACTIVATION_PATH":activation_path,
            "OUT":pathlib.Path(temp)/"OFFLINE_ONLY","CURRENT_ACTIVATION":None,"content_at":content_at,"api_json":api_json,
            "get_blob":get_blob,"save":save}
        exec(code,ns)
        exact_require=ns["require"]
        def tracked_require(value,message):
            predicates.append({"message":message,"pass":bool(value)})
            return exact_require(value,message)
        ns["require"]=tracked_require
        returned,error=None,None
        try: returned=ns["activation_guard"]()
        except Exception as exc: error={"type":type(exc).__name__,"message":str(exc)}
        if error is None:
            need(returned==activation and ns["CURRENT_ACTIVATION"]==activation,name+": exact return")
            need(set(outputs)=={"ACTIVATE.json","ACTIVATION_CUSTODY.json"},name+": two offline saves")
            need(outputs["ACTIVATE.json"]==activation,name+": exact activation data")
            need(outputs["ACTIVATION_CUSTODY.json"]["activation"]==identity(activation_raw),name+": exact saved activation pin")
        else:
            need(outputs=={} and ns["CURRENT_ACTIVATION"] is None,name+": no partial activation output")
    return {"name":name,"mutation":mutation,"success":error is None,"exception":error,"controller":identity(controller),
            "manifest":identity(d["manifest"]),"workflow":identity(workflow),"peer":identity(peer_raw),"release":identity(release_raw),
            "activation":identity(activation_raw),"context_is_actual_native_origin":not current,"offline_calls":calls,
            "require_evaluations":predicates,"offline_outputs":outputs,"network_requests":0,"native_invocations":0}
def run(spec,directory):
    need(spec["schema"]=="P196_NATIVE45_ACTIVATION_CONSUMER_SPEC_V1","Exact spec schema")
    need(spec["mode"]=="OFFLINE_EXACT_ACTIVATION_GUARD_ONLY","Offline-only mode")
    rows=spec["documents"]
    need(len(rows)==spec["document_count"]<=24 and len({r["key"] for r in rows})==len(rows),"Bounded unique roles")
    d={}
    for r in rows:
        raw=(directory/r["pin"]["git_blob"]).read_bytes()
        need(identity(raw)==r["pin"],"Whole pinned document "+r["key"]);d[r["key"]]=raw
    need(sum(map(len,d.values()))==spec["document_bytes"],"Whole byte total")
    need(identity(d["prior_controller"])["git_blob"]=="80625f602ad3f58c17fb477656035531d53cc541","Exact original44 controller")
    need(identity(d["controller"])["git_blob"]=="b49aee6bc852043e96801c517d3607f9e9d4595a","Exact current45 controller")
    need(identity(d["manifest"])["git_blob"]=="d63ba8d743afc0dbc77ca0af6ed0d2d485f02cbd","Same frozen proof manifest")
    old,new=d["prior_controller"].decode(),d["controller"].decode()
    expected={"git_blob":"7941191c0c58671d41a05cbbc65f7c86826dfd7f","bytes":1442429,"sha256":"ea87ff19df840184a4dc4265c3dfba9dc0c46f79bf31ba958d1c960a302dc4a5"}
    need(function(old,"validate_inputs")==function(new,"validate_inputs"),"Whole validation body byte-literal")
    need(identity(function(new,"validate_inputs").encode())==expected,"Exact retained validation identity")
    for n in ("require","sha","blobsha","identity","check","save","imports_of","get_blob","select_path","content_at","install_runtime","invoke_original_guard","import_type_audit","install_fresh_object","restore_qualified"):
        need(function(old,n)==function(new,n),"Literal retained function "+n)
    oldtree,oldcode=extract(old,spec["prior_functions"])
    tree,code=extract(new,spec["functions"])
    for n in ("REPO","WORKFLOW_PATH","CHECKPOINT_ROOT","MANIFEST_PIN","EXPECTED_COUNTS","CURRENT_CONSUMED_COUNT"):
        need(constant(oldtree,n)==constant(tree,n),"Literal proof constant "+n)
    receipt=json.loads(d["gate_receipt"])
    need(receipt["status"]=="ACTUAL_COMPLETE_DATA_VALIDATION_PASS" and receipt["closed"],"Actual44 gate closed")
    need(receipt["controller"]==identity(d["prior_controller"]) and receipt["manifest"]==identity(d["manifest"]),"Actual44 validation subjects")
    need(receipt["require_evaluations"]==6998 and receipt["require_sites"]==2326 and receipt["unvisited_require_sites"]==0 and receipt["failed_require_evaluations"]==0,"Full prior predicate coverage")
    context=json.loads(d["fixture_context"]);fixture=json.loads(d["activation_fixture"])
    need(context["schema"]=="P196_NATIVE45_TEST_ONLY_ACTIVATION_CONTEXT_V1" and context["not_an_actual_native_origin"] is True,"Explicit test-only context")
    for key in ("controller","manifest","workflow","peer","release"):
        need(fixture[key]==identity(d[key]),"Positive fixture binds exact reviewed "+key)
    cases=[]
    original=case("original44_status_failure",d,oldcode,oldtree,False)
    need(original["exception"]=={"type":"RuntimeError","message":"Independent executable control peer"},"Exact original44 exception reproduced offline")
    need(json.loads(d["failure44"])["message"]==original["exception"]["message"],"Original failure bytes joined")
    cases.append(original)
    positive=case("current45_exact_reviewed_bindings",d,code,tree,True)
    need(positive["success"],"Current exact activation consumer passes");cases.append(positive)
    negatives={"old_peer_status":"Independent executable control peer","wrong_peer_controller":"Independent executable control peer",
               "peer_findings":"Independent executable control peer","wrong_release_status":"Reviewed frozen Root release",
               "wrong_release_manifest":"Reviewed frozen Root release","wrong_activation_manifest":"Frozen manifest pin"}
    for mutation,message in negatives.items():
        row=case("negative_"+mutation,d,code,tree,True,mutation)
        need(row["exception"]=={"type":"RuntimeError","message":message},"Exact negative rejection "+mutation);cases.append(row)
    return {"schema":"P196_NATIVE45_ACTIVATION_CONSUMER_RESULT_V1","status":"PASS_EXACT_ACTIVATION_CONSUMER",
            "controller":identity(d["controller"]),"manifest":identity(d["manifest"]),"peer":identity(d["peer"]),
            "release":identity(d["release"]),"activation_fixture":identity(d["activation_fixture"]),
            "retained_validation":expected,"retained_data_gate":identity(d["gate_receipt"]),"selected_functions":spec["functions"],
            "document_count":len(d),"document_bytes":sum(map(len,d.values())),"cases":cases,
            "comparisons":len(CHECKS),"checks":CHECKS,"findings":[],
            "execution":{"offline_guard_cases":len(cases),"network_requests":0,"controller_module":0,"controller_main":0,
                         "validate_inputs":0,"source":0,"type":0,"restore":0,"runtime":0,"observer":0,"adopter":0,"git_ref_changes":0}}
if __name__=="__main__":
    spec_path,directory,result_path=map(pathlib.Path,sys.argv[1:])
    try: result=run(json.loads(spec_path.read_text()),directory)
    except Exception as exc:
        result={"schema":"P196_NATIVE45_ACTIVATION_CONSUMER_RESULT_V1","status":"CHECKER_FAILURE",
                "exception":{"type":type(exc).__name__,"message":str(exc)},"comparisons":len(CHECKS),
                "checks":CHECKS,"findings":[str(exc)]}
    result_path.write_bytes(encode(result))
    print(json.dumps({"status":result["status"],"comparisons":result["comparisons"],"findings":len(result["findings"])},sort_keys=True))
    sys.exit(0 if result["status"]=="PASS_EXACT_ACTIVATION_CONSUMER" and not result["findings"] else 1)
