#!/usr/bin/env python3
"""Data-only tuple repair comparison. No controller import or execution."""
import ast,hashlib,json,pathlib,sys
p=pathlib.Path(__file__).resolve().parent
i=json.loads((p/"TupleRepairInputs.json").read_text())
old=i["original_runner"];new=i["selected_runner"];checks=[]
def ident(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def req(x,msg):
    if not x: raise AssertionError(msg)
def ck(name,fn):
    try: checks.append({"id":name,"pass":True,"evidence":fn()})
    except Exception as e: checks.append({"id":name,"pass":False,"error":type(e).__name__+": "+str(e)})
def constants(s):
    tree=ast.parse(s)
    return {n.targets[0].id:ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
o=constants(old);n=constants(new)
targets=[tuple(row) for row in i["expected_targets"]]
providers=[tuple(row) for row in i["expected_providers"]]
def prior_target():
    req(all(type(x) is list for x in o["EXPECTED_TARGETS"]),"old target representation")
    req(targets!=o["EXPECTED_TARGETS"],"old target guard did not reject")
    req([list(x) for x in targets]==o["EXPECTED_TARGETS"],"old target values")
    return {"original_guard_rejects":True,"unchanged_value_rows":len(targets)}
ck("original_target_blocker_reproduced",prior_target)
def prior_provider():
    req(all(type(x) is list for x in o["EXPECTED_PROVIDERS"]),"old provider representation")
    req(providers!=o["EXPECTED_PROVIDERS"],"old provider guard did not reject")
    req([list(x) for x in providers]==o["EXPECTED_PROVIDERS"],"old provider values")
    return {"original_guard_rejects":True,"unchanged_value_rows":len(providers)}
ck("original_provider_blocker_reproduced",prior_provider)
def fixed_target():
    req(all(type(x) is tuple for x in n["EXPECTED_TARGETS"]) and targets==n["EXPECTED_TARGETS"],"selected target guard")
    return {"guard_matches":True,"targets":len(targets)}
ck("selected_target_guard_matches",fixed_target)
def fixed_provider():
    req(all(type(x) is tuple for x in n["EXPECTED_PROVIDERS"]) and providers==n["EXPECTED_PROVIDERS"],"selected provider guard")
    return {"guard_matches":True,"providers":len(providers)}
ck("selected_provider_guard_matches",fixed_provider)
def patch():
    v=old
    for d in i["patches"]:
        req(v.count(d["before"])==1,"nonunique patch")
        v=v.replace(d["before"],d["after"],1)
    req(v==new and len(i["patches"])==2,"whole two-block patch")
    return {"patches":2,"other_source_bytes_unchanged":True}
ck("exact_two_block_patch",patch)
def body():
    req(old[old.index("def now():"):]==new[new.index("def now():"):],"function bodies changed")
    req(old[:old.index("EXPECTED_TARGETS =")]==new[:new.index("EXPECTED_TARGETS =")],"imports/header changed")
    return {"helpers_main_native_gates_failure_finally_literal":True}
ck("all_executable_function_bodies_unchanged",body)
def files():
    for name,pin in i["unchanged_prepared_files"].items():
        x=ident((p/name).read_bytes())
        req(all(x[k]==pin[k] for k in ("bytes","sha256","git_blob")),name)
    return {"manifest_and_cache_unchanged":True}
ck("manifest_and_cache_unchanged",files)
def other():
    req(n["EXPECTED_REPOSITORY"]==o["EXPECTED_REPOSITORY"],"repository")
    req(n["EXPECTED_PENDING_GIT_COPIES"]==o["EXPECTED_PENDING_GIT_COPIES"]==[],"copy scope")
    req(len(targets)==8 and len(providers)==66,"scope")
    return {"target_or_provider_values_changed":0}
ck("other_constants_and_scope_unchanged",other)
def local():
    req((p/"LocalEightFifteenNative.py").read_text()==new,"materialized selected source")
    x=ident(new.encode())
    req(all(x[k]==i["selected_pin"][k] for k in ("bytes","sha256","git_blob")),"selected pin")
    return x
ck("selected_local_identity",local)
r={"schema":"p196.local-eight-tuple-repair-comparison.v1","status":"PASS" if all(x["pass"] for x in checks) else "FAILED","checks":checks,"passed":sum(x["pass"] for x in checks),"total":len(checks),"original_blocker_preserved":True,"original_author_first":"e5deba8ccc6a94fa94f2226dfbb8f9511b5e663a","candidate_changes":"Only the two top-level constant containers.","controller_imports":0,"controller_executions":0,"native_invocations":0,"accepted_provider_rechecks_or_reexecution":0,"historical_passed_checks_replayed":0}
(p/"TupleRepairComparison.json").write_text(json.dumps(r,indent=2)+"\n")
print(json.dumps({"status":r["status"],"passed":r["passed"],"total":r["total"]}))
sys.exit(0 if r["status"]=="PASS" else 1)
