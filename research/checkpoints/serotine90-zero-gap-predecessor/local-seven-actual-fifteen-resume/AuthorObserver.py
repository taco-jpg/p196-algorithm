#!/usr/bin/env python3
"""Data-only author comparison. Never imports or executes the prepared controller."""
import ast, hashlib, json, pathlib, re, sys

input_path, output_path = map(pathlib.Path, sys.argv[1:3])
D = json.loads(input_path.read_text())
B, S = D["baseline"], D["selected"]
M, BM = json.loads(S["manifest_text"]), json.loads(B["manifest_text"])
C = json.loads(S["cache_text"])
R, ST, SUMS = [json.loads(D[k]["text"]) for k in
               ("original_result", "original_stages", "original_checksums")]
old, new = B["runner_text"], S["runner_text"]
rows = []
def ident(data):
    if isinstance(data, str):
        data = data.encode()
    return {"bytes":len(data), "sha256":hashlib.sha256(data).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
def same(a,b):
    return all(a[k] == b[k] for k in ("bytes","sha256")) and (
        not a.get("git_blob") or not b.get("git_blob") or a["git_blob"] == b["git_blob"])
def check(name, fn):
    try:
        detail = fn()
        if detail is False:
            raise AssertionError(name)
        rows.append({"check":name,"pass":True,"detail":detail})
    except Exception as e:
        rows.append({"check":name,"pass":False,"error":type(e).__name__+": "+str(e)})
def require(value, detail):
    if not value:
        raise AssertionError(detail)
def parse_constants(text):
    return {node.targets[0].id:ast.literal_eval(node.value)
            for node in ast.parse(text).body
            if isinstance(node,ast.Assign) and len(node.targets)==1
            and isinstance(node.targets[0],ast.Name)
            and node.targets[0].id.startswith("EXPECTED_")}
def helpers(text):
    return {node.name:ast.get_source_segment(text,node)
            for node in ast.walk(ast.parse(text))
            if isinstance(node,ast.FunctionDef) and node.name!="main"}
def full_headers(text):
    result=[]
    for match in re.finditer(r"(?m)^theorem\s+([A-Za-z0-9_']+)\b",text):
        end=text.find(":= by",match.start())
        require(end>=0,"public theorem delimiter missing")
        result.append(text[match.start():end])
    return result
def patch(text, patches):
    for p in patches:
        require(text.count(p["before"])==1,"nonunique patch "+p.get("label",p.get("id","?")))
        text=text.replace(p["before"],p["after"],1)
    return text
def verified_inputs():
    details=[]
    for group in (B,S):
        for name in ("runner","manifest","cache"):
            require(same(ident(group[name+"_text"]),group[name]),name+" input pin mismatch")
            details.append(group[name]["git_blob"])
    for name in ("original_result","original_stages","original_checksums"):
        require(same(ident(D[name]["text"]),D[name]["identity"]),name+" pin mismatch")
    for item in D["cache_inputs"]:
        require(same(ident(item["body"]),item),item["git_blob"]+" cache mismatch")
    require(len(D["cache_inputs"])==18,"cache body count")
    return {"top_inputs":len(details)+3,"cache_bodies":18}
check("Exact frozen input identities",verified_inputs)
check("Twenty unique exact runner patches",
      lambda: (require(len(D["patch_plan"]["patches"])==20,"patch count"),
               require(patch(old,D["patch_plan"]["patches"])==new,"reconstruction differs"),
               {"patch_count":20})[-1])
def constant_check():
    K=parse_constants(new)
    want=[(t["module"],t["source"]["git_blob"],t["audit"]["git_blob"]) for t in M["targets"]]
    wp=[(p["module"],p["source"]["git_blob"],p["object"]["sha256"],p["origin"])
        for p in M["providers"]]
    require(K["EXPECTED_TARGETS"]==want and all(type(x) is tuple for x in K["EXPECTED_TARGETS"]),
            "target tuple constant differs")
    require(K["EXPECTED_PROVIDERS"]==wp and all(type(x) is tuple for x in K["EXPECTED_PROVIDERS"]),
            "provider tuple constant differs")
    require(K["EXPECTED_PENDING_GIT_COPIES"]==parse_constants(old)["EXPECTED_PENDING_GIT_COPIES"],
            "pending raw publication scope changed")
    return {"targets":len(want),"providers":len(wp),"inner_containers":"tuple"}
check("Typed target/provider constants and preserved raw-publication scope",constant_check)
def unchanged_helpers():
    h0,h1=helpers(old),helpers(new)
    require(len(h0)==13 and h0==h1,"one of thirteen helper bodies changed")
    return {"count":13,"names":sorted(h1)}
check("All thirteen helper bodies byte-identical",unchanged_helpers)
def suffix():
    mark="        for target, source_path, audit_path, object_path in rows:\n"
    require(old.count(mark)==new.count(mark)==1,"native suffix marker")
    a,b=old[old.index(mark):],new[new.index(mark):]
    require(a.replace("PASS_EIGHT_REMAINING_MODULES","PASS_SEVEN_REMAINING_MODULES")==b,
            "native/finalization suffix changed beyond success label")
    return {"bytes":len(b.encode()),"comparison":"whole compile/replay/audit/except/finally suffix"}
check("Whole native loop and finalization unchanged except success label",suffix)
def selected_scope():
    targets=M["targets"]
    require(len(targets)==7 and sum(len(t["axiom_endpoints"]) for t in targets)==8,"7/8 scope")
    require(all(t["native_mode"]=="COMPILE_REPLAY_AUDIT" for t in targets),"mode scope")
    seq=[t["module"].split(".")[-1]+"-"+g for t in targets
         for g in ("compile","official-replay","imported-audit")]
    require(seq==M["remaining_native_stage_sequence"] and len(seq)==21,"21 gate sequence")
    require([t["module"] for t in targets]==[t["module"] for t in BM["targets"][1:]],"original order changed")
    require(R["modules"][0]["module"] not in [t["module"] for t in targets],"accepted first repeated")
    return {"modules":7,"endpoints":8,"new_gates":21,"accepted_first_excluded":True}
check("Exactly seven original remaining modules and twenty-one gates",selected_scope)
def original_receipts():
    require(R["status"]=="FAILED" and len(R["accepted_providers"])==66 and len(R["modules"])==1,
            "original acceptance partition")
    require(ST==M["prior_run"]["original_all_stage_receipts"] and len(ST)==6,"whole stage receipts")
    native=[x for x in ST if x["target_stage"]]
    require(native==R["native_stages"] and len(native)==4,"native stage sequence")
    require([x["returncode"] for x in native]==[0,0,0,1],"three successes one failure")
    require([x["stage"] for x in native]==M["prior_run"]["native_stage_sequence"],"native names")
    require(R["execution_id"]==M["prior_run"]["execution_id"] and
            R["source_commit"]==M["prior_run"]["source_commit"],"original execution identity")
    return {"total_stages":6,"successful_native":3,"failed_native":1}
check("Exact original six-stage receipt history",original_receipts)
def provenance():
    first=R["modules"][0]
    require(first["stage_provenance"]["mode"]=="THREE_NEW_GATES" and
            first["stage_provenance"]["stages"]==R["native_stages"][:3],"F15 provenance")
    require(all(first[k]=="PASS" for k in ("compile","official_replay","imported_full_audit")),"F15 gate status")
    require(R["original_accepted_stage_provenance"]==
            M["prior_run"]["inherited_original_accepted_stage_provenance"],"G14/LowerFive provenance")
    require(len(R["original_accepted_stage_provenance"])==2,"inherited provenance count")
    return {"current":first["module"],"inherited":[x["module"] for x in R["original_accepted_stage_provenance"]]}
check("F15 acceptance and original G14/LowerFive stage provenance retained",provenance)
def provider_pins():
    original={x["module"]:x for x in R["accepted_providers"]+R["modules"]}
    previous={x["module"]:x for x in BM["providers"]+BM["targets"][:1]}
    require(len(original)==len(M["providers"])==67,"provider count")
    details=[]
    for p in M["providers"]:
        o=original[p["module"]]
        require(p["imports"]==previous[p["module"]]["imports"],"import graph "+p["module"])
        for kind in ("source","object","audit","trace"):
            if kind in p:
                require(kind in o and same(p[kind],o[kind]),kind+" identity "+p["module"])
        require(p["local_acceptance_kind"]==("prior_new_module" if p["module"]==R["modules"][0]["module"]
                                           else "inherited"),"acceptance origin "+p["module"])
        details.append({"module":p["module"],"source":p["source"]["git_blob"],
                        "object":p["object"]["git_blob"],"imports":p["imports"]})
    return {"count":67,"identities":details}
check("All sixty-seven original source/object/audit/trace and import identities",provider_pins)
def closure():
    P={p["module"]:p for p in M["providers"]}
    T={t["module"]:t for t in M["targets"]}
    required=set()
    def visit(module):
        if not module.startswith("P196."): return
        if module in T:
            for dep in T[module]["imports"]: visit(dep)
        else:
            require(module in P,"missing accepted dependency "+module)
            if module in required: return
            required.add(module)
            for dep in P[module]["imports"]: visit(dep)
    for t in M["targets"]: visit(t["module"])
    require(required==set(M["recursive_required_accepted_modules"]) and len(required)==50,"required closure")
    require(set(P)-required==set(M["accepted_extra_custody_only"]) and len(set(P)-required)==17,"custody complement")
    seen=set(P)
    for t in M["targets"]:
        require(all(not dep.startswith("P196.") or dep in seen for dep in t["imports"]),"forward dependency")
        seen.add(t["module"])
    return {"required_accepted":50,"custody_only":17,"forward_dependencies":0}
check("Exact recursive required closure and topological target order",closure)
cache_by_sha={x["git_blob"]:x for x in D["cache_inputs"]}
def cache_check():
    required=[(M["prior_failure"]["repair_record"],"explicit-selected-repair")]
    required.extend((x["pin"],x["label"]) for x in M["setup_failure_403"]["files"])
    for t in M["targets"]:
        leaf=t["module"].split(".")[-1]
        required.extend(((t["source"],leaf+"-source"),(t["audit"],leaf+"-audit")))
    rows={}
    for pin,label in required:
        key=pin["git_blob"]
        row=rows.setdefault(key,{k:pin[k] for k in ("bytes","git_blob","sha256")})
        row.setdefault("filename",key+".utf8")
        row.setdefault("labels",[]).append(label)
    expected={"schema":"p196.pinned-utf8-blob-cache.v1","entries":sorted(rows.values(),key=lambda x:x["git_blob"])}
    require(C==expected and len(C["entries"])==18,"exact cache constructor")
    require({x["git_blob"] for x in C["entries"]}==set(cache_by_sha),"cache bodies")
    require(same(ident(S["cache_text"]),M["input_cache"]["index"]),"manifest cache pin")
    return {"entries":18,"exact_labels":True}
check("Exact runner cache constructor and all eighteen bindings",cache_check)
def repairs():
    reports=[]
    for key,index,original_key in (("actual_fifteen",0,"failed_source_original"),
                                  ("preventive_sixteen",3,"preventive_source_original")):
        rep=D["source_repairs"][key]
        orig=D[original_key]["text"]
        src=cache_by_sha[M["targets"][index]["source"]["git_blob"]]["body"]
        require(patch(orig,rep["patches"])==src,key+" exact repair")
        require(full_headers(orig)==full_headers(src),key+" public headers changed")
        require(same(rep["selected_source"],M["targets"][index]["source"]),key+" selected source pin")
        require(same(rep["unchanged_full_audit"],M["targets"][index]["audit"]),key+" audit changed")
        reports.append({"kind":key,"patch_count":len(rep["patches"]),"public_headers":len(full_headers(src))})
    require(M["targets"][0]["repair_peer"]["git_blob"]=="09981d062f383176cbc038502be18445b4e5c7d6","F15 peer")
    require(M["targets"][3]["repair_peer"]["git_blob"]=="76b2ae3f7722cbb2812216db18f503b10345cdf9","G16 peer")
    return reports
check("Two exact reviewed source repairs and unchanged complete public types/audits",repairs)
def other_targets():
    for index,t in enumerate(M["targets"]):
        prior=BM["targets"][index+1]
        require(t["audit"]==prior["audit"],"audit identity changed")
        require(t["imports"]==prior["imports"] and t["axiom_endpoints"]==prior["axiom_endpoints"],"public target API changed")
        if index not in (0,3): require(t["source"]==prior["source"],"unrelated source changed")
    return {"unchanged_source_modules":5,"unchanged_audits":7,"unchanged_endpoint_lists":7}
check("Other five source bodies and all seven audit identities unchanged",other_targets)
def endpoint_texts():
    details=[]
    for t in M["targets"]:
        src=cache_by_sha[t["source"]["git_blob"]]["body"]
        audit=cache_by_sha[t["audit"]["git_blob"]]["body"]
        for endpoint in t["axiom_endpoints"]:
            leaf=endpoint.rsplit(".",1)[1]
            require(re.search(r"(?m)^theorem\s+"+re.escape(leaf)+r"\b",src),"source endpoint missing")
            for label,text in (("source",src),("audit",audit)):
                printed=re.findall(r"(?m)^#print axioms\s+(\S+)",text)
                require(endpoint in printed or
                        (leaf in printed and (("namespace "+t["module"]) in text or
                         ("open "+t["module"]) in text)),label+" scoped print endpoint missing")
            require(endpoint in audit or (leaf in audit and ("open "+t["module"]) in audit),
                    "audit provider application missing")
            details.append(endpoint)
    return {"count":len(details),"endpoints":details}
check("Eight source/public imported-audit endpoint bindings",endpoint_texts)
def runtime():
    for key in ("toolchain","lean_version_exact","platform","checker","runtime_pins","limits","allowed_axioms"):
        require(M[key]==BM[key],key+" changed")
    for key in ("lean_root","checker_executable","runtime_authentication","activation_required","activation_schema"):
        require(M["local_execution"][key]==BM["local_execution"][key],key+" changed")
    require(M["local_execution"]["network_calls"]==0 and
            M["local_execution"]["accepted_provider_raw_copy_bytes"]==0 and
            not M["local_execution"]["checker_copy"] and not M["local_execution"]["toolchain_install"],
            "new copy/install/network")
    require(M["status"]=="NOT_EXECUTED_NOT_DEPLOYED","prepared status")
    return {"native_execution":0,"runtime_changed":False,"accepted_rebuilds":0,"accepted_replays":0}
check("Unchanged authenticated runtime, limits, axioms and activation requirement",runtime)
def finite_owned_members():
    donor=pathlib.Path(M["local_execution"]["donor_root"])
    owned=pathlib.Path("/workspace/scratch/0650993c5835").resolve()
    detail=[]
    for p in M["providers"]:
        for kind,relative in p["local_members"].items():
            path=donor/relative
            actual=path.resolve(strict=True)
            require(actual.is_relative_to(owned),"foreign volatile reference "+str(actual))
            observed=ident(path.read_bytes())
            require(same(observed,p[kind]),"raw provider pin "+p["module"]+" "+kind)
            require(same(observed,SUMS[relative]),"donor raw checksum "+relative)
            detail.append({"module":p["module"],"kind":kind,"relative":relative,
                           "resolved":str(actual),"identity":observed})
    require(len(detail)==192,"finite raw member count")
    object_names={x.name for x in donor.glob("objects/lib/lean/**/*.olean")}
    require(len(object_names)==67,"accepted object roster includes failed/new target")
    return {"members":192,"provider_count":67,"raw_bytes_read":sum(x["identity"]["bytes"] for x in detail),
            "raw_bytes_copied":0,"observations":detail}
check("All 192 finite accepted raw references exist and are owned/exact",finite_owned_members)
def evidence_pins():
    donor=pathlib.Path(M["local_execution"]["donor_root"])
    refs=sorted(k for k in SUMS if not k.endswith(".olean"))
    require(refs==M["local_execution"]["evidence_reference_members"] and len(refs)==567,"evidence roster")
    for name in M["original_evidence_files"]:
        pin=M["local_execution"]["receipt_pins"][name]
        require(same(ident((donor/name).read_bytes()),pin),"original evidence "+name)
        if name!="SHA256SUMS.json": require(same(pin,SUMS[name]),"original checksum "+name)
    require(len(M["original_evidence_files"])==13,"original evidence count")
    return {"historical_evidence_references":567,"exact_original_top_files":13,"copied":0}
check("Complete original evidence roster and thirteen exact top receipts",evidence_pins)
result={"schema":"p196.local-seven-author-first.v1",
        "status":"PASS" if all(x["pass"] for x in rows) else "FAILED",
        "input":ident(input_path.read_bytes()),"selected":{k:S[k] for k in ("runner","manifest","cache")},
        "passed":sum(x["pass"] for x in rows),"total":len(rows),"checks":rows,
        "execution":{"controller":0,"Lean":0,"checker":0,"provider_replays":0,"ref_mutations":0},
        "qualification":"Python parses controller text as data; no prepared controller import/execution or native proof call."}
output_path.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
print(json.dumps({"status":result["status"],"passed":result["passed"],"total":result["total"],
                  "failures":[x for x in rows if not x["pass"]],"output":str(output_path)}))
