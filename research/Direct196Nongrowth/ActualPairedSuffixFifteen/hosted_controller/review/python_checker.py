#!/usr/bin/env python3
"""Independent data-only hosted adaptation checks. No generated controller import."""
import ast, hashlib, json, pathlib, sys
root=pathlib.Path(__file__).resolve().parent
data=json.loads((root/"INPUTS.json").read_bytes())
checks=[]
def check(name,ok,details=None):
    row={"name":name,"passed":bool(ok)}
    if details is not None: row["details"]=details
    checks.append(row)
    if not ok: raise AssertionError(name)
def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
current=data["current"]; baseline=data["baseline"]
asts={}
for side,files in [("current",current),("baseline",baseline)]:
    for name,source in sorted(files.items()):
        asts[(side,name)]=ast.parse(source,filename=side+"/"+name)
        check("Parse "+side+"/"+name,True,pin(source.encode()))
check("Eight exact active Python files",len(current)==8 and set(current)==set(baseline))
allowed={("actual_paired_gate.py","main"),("archive_inventory.py","inventory"),("save_job_outcomes.py","main")}
unchanged=[]
changed=[]
for name in sorted(current):
    old={n.name:n for n in asts[("baseline",name)].body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
    new={n.name:n for n in asts[("current",name)].body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
    check("Same top-level function inventory "+name,set(old)==set(new))
    for key,node in old.items():
        equal=ast.dump(node,include_attributes=False)==ast.dump(new[key],include_attributes=False)
        if (name,key) not in allowed:
            check("Unchanged function "+name+"::"+key,equal)
            unchanged.append([name,key])
        else:
            check("Only authorized function changed "+name+"::"+key,not equal)
            changed.append([name,key])
check("Only three changed active function bodies",len(changed)==3)
for name in sorted(current):
    if name not in {r["path"] for r in data["recipes"]}:
        check("Whole unchanged Python file "+name,current[name]==baseline[name])
for name in sorted({r["path"] for r in data["recipes"]}):
    s=baseline[name]
    for r in [x for x in data["recipes"] if x["path"]==name]:
        check("Exact recipe before "+str(r["ordinal"]),pin(s.encode())==r["before"])
        check("Recipe count "+str(r["ordinal"]),s.count(r["old"])==r["occurrences"])
        s=s.replace(r["old"],r["new"])
        check("Exact recipe after "+str(r["ordinal"]),pin(s.encode())==r["after"])
    check("Exact current file from recipes "+name,s==current[name])
driver=asts[("current","actual_paired_gate.py")]
main=next(n for n in driver.body if isinstance(n,ast.FunctionDef) and n.name=="main")
requires={}
for n in ast.walk(main):
    if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=="require" and len(n.args)>=2 and isinstance(n.args[1],ast.Constant):
        requires[n.args[1].value]=n.args[0]
messages=["Only the assigned isolated hosted push is allowed","Exact hosted source/run/first-attempt identity required"]
check("Both concrete identity guards",all(m in requires for m in messages))
guard_nodes=[requires[m] for m in messages]
env={"GITHUB_ACTIONS":"true","GITHUB_REPOSITORY":"taco-jpg/p196-algorithm","GITHUB_EVENT_NAME":"push",
     "GITHUB_REF_NAME":data["branch"],"GITHUB_REF":"refs/heads/"+data["branch"],
     "GITHUB_SHA":"a"*40,"GITHUB_RUN_ID":"123456","GITHUB_RUN_ATTEMPT":"1"}
class FakeOS:
    def __init__(self,e): self.environ=e
def guards(e):
    return all(eval(compile(ast.Expression(n),"<actual-hosted-identity>","eval"),
                    {"os":FakeOS(e),"BRANCH":data["branch"]}) for n in guard_nodes)
check("Exact positive synthetic first-attempt identity",guards(env))
rejects=[]
for key,value in [
 ("GITHUB_ACTIONS","false"),("GITHUB_REPOSITORY","other/repository"),("GITHUB_EVENT_NAME","workflow_dispatch"),
 ("GITHUB_REF_NAME","main"),("GITHUB_REF","refs/heads/main"),("GITHUB_SHA","g"*40),
 ("GITHUB_SHA","a"*39),("GITHUB_RUN_ID","not-a-run"),("GITHUB_RUN_ATTEMPT","2"),("GITHUB_RUN_ATTEMPT","")]:
    x=dict(env);x[key]=value
    check("Reject synthetic identity "+key+"="+value,not guards(x))
    rejects.append({"field":key,"value":value})
mode_call=next(n for n in ast.walk(main) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=="add_mutually_exclusive_group")
check("Explicit required mode group",any(k.arg=="required" and isinstance(k.value,ast.Constant) and k.value.value is True for k in mode_call.keywords))
mode_flags=[n.args[0].value for n in ast.walk(main) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and isinstance(n.func.value,ast.Name) and n.func.value.id=="mode" and n.func.attr=="add_argument"]
check("Only prepare-only or execute-hosted",mode_flags==["--prepare-only","--execute-hosted"])
runtime_guard=requires["Explicit Root-owned hosted execution required"]
check("Hosted execution attribute used",isinstance(runtime_guard,ast.Attribute) and runtime_guard.attr=="execute_hosted")
run_calls=[n for n in ast.walk(main) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=="run_stage"]
check("Exactly compile replay audit native sites",[n.args[0].value for n in run_calls]==["compile","replay","audit"])
old_main=next(n for n in asts[("baseline","actual_paired_gate.py")].body if isinstance(n,ast.FunctionDef) and n.name=="main")
old_calls=[n for n in ast.walk(old_main) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=="run_stage"]
for a,b in zip(old_calls,run_calls):
    check("Exact native command AST "+a.args[0].value,ast.dump(a,include_attributes=False)==ast.dump(b,include_attributes=False))
loop=next(n for n in ast.walk(asts[("current","archive_inventory.py")]) if isinstance(n,ast.For) and isinstance(n.iter,ast.Call) and isinstance(n.iter.func,ast.Name) and n.iter.func.id=="enumerate")
class Bound: pass
bound=Bound();bound.PREFIX_MODULES={m:None for m in data["old_order"][-5:]};bound.SCOPE=data["scope"]
plan={"modules":[{"module":m} for m in data["old_order"][-5:]+data["new_order"]]}
projection=list(eval(compile(ast.Expression(loop.iter),"<actual-suffix-projection>","eval"),{"binding":bound,"plan":plan}))
check("Run indices exactly0..14",[i for i,r in projection]==list(range(15)))
check("Run modules exact suffix15",[r["module"] for i,r in projection]==data["new_order"])
check("Admitted first5 never in native projection",not(set(data["old_order"][-5:])&{r["module"] for i,r in projection}))
append=next(n for n in ast.walk(loop) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=="append")
for i,row in projection:
    module=row["module"]
    # Evaluate only the literal expected-path and presence expressions from the actual inventory loop.
    scope={"binding":bound,"index":i,"row":row,"rows":{}}
    for statement in loop.body:
        if isinstance(statement,ast.Assign):
            exec(compile(ast.Module(body=[statement],type_ignores=[]),"<actual-inventory-assignment>","exec"),scope)
        elif isinstance(statement,ast.AugAssign):
            exec(compile(ast.Module(body=[statement],type_ignores=[]),"<actual-inventory-augmentation>","exec"),scope)
    record=eval(compile(ast.Expression(append.args[0]),"<actual-inventory-presence>","eval"),scope)
    check("Module evidence index "+str(i),record["index"]==i and record["original_index"]==i+5 and record["module"]==module)
    check("Twelve actual success/failure paths "+str(i),len(record["paths"])==12 and all(v["present"] is False and v["pin"] is None for v in record["paths"].values()))
    check("All stages covered "+str(i),all(any(k.endswith("/evidence/"+st+suf) for k in record["paths"]) for st in ["compile","replay","audit"] for suf in [".json",".log"]))
out_tree=asts[("current","save_job_outcomes.py")]
result=next(n.value for n in ast.walk(out_tree) if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=="result" for t in n.targets))
result_scope=next(v for k,v in zip(result.keys,result.values) if isinstance(k,ast.Constant) and k.value=="scope")
check("Actual outcomes current15/full17/old62",ast.literal_eval(result_scope)==data["scope"])
for key in ["source_commit","workflow_run","workflow_attempt","workflow_branch"]:
    check("Success/failure result identity field "+key,current["actual_paired_gate.py"].count('"'+key+'":')==4)
check("No local-only identity remains",'"ROOT_OWNED_LOCAL"' not in current["actual_paired_gate.py"] and '"workflow_run": None' not in current["actual_paired_gate.py"])
check("Failure completed prefix retained",'"accepted_modules": accepted' in current["actual_paired_gate.py"] and '"uncompleted_modules": MODULES[len(accepted):]' in current["actual_paired_gate.py"])
report={"schema":"p196-independent-hosted-suffix15-python-delta-review-v1","status":"PASS_DATA_ONLY","check_count":len(checks),
        "checks":checks,"unchanged_functions":unchanged,"changed_functions":changed,"executed_identity_rejections":rejects,
        "input":pin((root/"INPUTS.json").read_bytes()),"qualification":"Reconstructed cloud text only. Python AST, exact literal recipes, extracted identity expressions and archive path projection. No generated controller/preparer imports, native runtime, old binary reads, source proofs or provider acquisition.",
        "native":0,"old_binary_reads":0,"provider_original_acquisitions":0,"ref_actions":0}
raw=(json.dumps(report,indent=2,ensure_ascii=False)+"\n").encode()
(root/"PYTHON_REVIEW.json").write_bytes(raw)
print(json.dumps({"status":report["status"],"checks":len(checks),"report":pin(raw),"python_version":sys.version}))
