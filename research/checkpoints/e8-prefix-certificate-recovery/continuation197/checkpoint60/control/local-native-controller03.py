from pathlib import Path
import argparse,fcntl,hashlib,importlib.util,json,math,os,re,time
WORK=Path("/workspace/scratch/e8e69f9d0f3e/p196-root197")
helper=WORK/"local-variable-root01/controls/strict_original01.py"
raw=helper.read_bytes()
assert hashlib.sha256(raw).hexdigest()=="7238344f188dc044a77e9fce66021b79d2be4b28000a995ca24f96387aef5115"
spec=importlib.util.spec_from_file_location("root197_original_stage_helpers",helper)
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
ap=argparse.ArgumentParser();ap.add_argument("--case",required=True);args=ap.parse_args()
case_path=Path(args.case).resolve();root=case_path.parent;case=json.loads(case_path.read_text())
assert root.is_relative_to(WORK/"native-cases")
module=case["module"];assert re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*",module)
g.ROOT=root
lock=(WORK/"local-native-budget.lock").open("a");fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
budget_path=WORK/"local-native-budget.json";budget=json.loads(budget_path.read_text())
assert budget["original_seconds"]==19800 and budget["next_remaining_seconds"]>=3780
assert not (root/"evidence/ENTRY_INTENT.json").exists()
source=root/"sources"/(module+".lean");audit=root/"audits"/(module+"FullTypeAudit01.lean")
assert g.pin(source)==case["source"] and g.pin(audit)==case["audit"]
for p in [source,audit]:
    text=p.read_text()
    assert not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b",text)
    assert "skipKernel" not in text and "debug." not in text
runtime=json.loads((WORK/"custody/local-toolchain-comparison.json").read_text())
assert runtime["status"]=="PASS" and runtime["checked_regular_files"]==4605 and not runtime["missing"] and not runtime["mismatch"]
lean=Path(runtime["path"])/"bin/lean";checker=WORK/"runtime-tools/lean4checker"
assert g.pin(lean)["sha256"]=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
assert g.pin(checker)["sha256"]=="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
start=time.monotonic();deadline=start+budget["next_remaining_seconds"]
providers=json.loads((WORK/"custody/local-accepted89-restore.json").read_text())["providers"];assert len(providers)==89
rows=[{"module":x["module"],"object":x["object"],"path":str(WORK/"provider-cache/math16-accepted89/objects"/(x["module"].replace(".","/")+".olean"))} for x in providers]
for x in case.get("additional_providers",[]):
    receipt=json.loads(Path(x["receipt_path"]).read_text())
    assert receipt["status"]=="PASS_STRICT_REPLAY_FULL_AUDIT" and receipt["object"]==x["object"] and receipt["module"]==x["module"]
    rows.append(x)
assert len({x["module"] for x in rows})==len(rows)
for x in rows:
    p=Path(x["path"]);assert g.pin(p)==x["object"]
    q=root/"objects"/(x["module"].replace(".","/")+".olean");q.parent.mkdir(parents=True,exist_ok=True)
    if q.exists():assert g.pin(q)==x["object"]
    else:os.link(p,q)
target=root/"objects"/(module+".olean");assert not target.exists()
env=g.child_env({"lean":{"path":str(lean)}})
intent={"status":"ENTRY_INTENT_NO_AUTOMATIC_REENTRY","module":module,"case":g.pin(case_path),"controller":g.pin(Path(__file__)),"source":case["source"],"audit":case["audit"],"budget":budget,"providers":rows,"provider_compile_calls":0,"provider_replay_calls":0,"runtime_comparison":g.pin(WORK/"custody/local-toolchain-comparison.json"),"checker_custody":g.pin(WORK/"custody/local-math18-restore.json")}
g.save(root/"evidence/ENTRY_INTENT.json",intent)
records=[]
result={"schema":"root197-local-native-result-v1","module":module,"source":case["source"],"audit":case["audit"],"case":g.pin(case_path),"status":"NOT_ACCEPTED","stages":records,"budget_prior":budget,"provider_count":len(rows),"provider_compile_calls":0,"provider_replay_calls":0,"P196":"OPEN"}
folder=root/"evidence"/module
try:
    record=g.stage(folder,"strict-build",[str(lean),"-j1","-s131072","-Dprofiler=true","-Dprofiler.threshold=100","-DElab.async=false","-o",str(target),module+".lean"],env,deadline);records.append(record)
    g.need(record["status"]=="PASS","Strict compilation failed")
    obj=g.pin(target);result["object"]=obj
    g.need("sorryAx" not in (folder/"strict-build.log").read_text(),"Unjustified proof dependency")
    record=g.stage(folder,"official-same-object-replay",[str(checker),"-v",module],env,deadline);records.append(record)
    g.need(record["status"]=="PASS","Original checker replay failed");g.need(g.pin(target)==obj,"Object changed during replay")
    record=g.stage(folder,"imported-full-type-axiom-audit",[str(lean),"-j1","-s131072",str(audit)],env,deadline);records.append(record)
    g.need(record["status"]=="PASS","Full imported audit failed");g.need(g.pin(target)==obj,"Object changed during full audit")
    output=(folder/"imported-full-type-axiom-audit.log").read_text();g.need("sorryAx" not in output,"Unjustified proof dependency")
    found={}
    for name,body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",output,re.S):
        names=sorted(x.strip() for x in body.split(",") if x.strip());g.need(set(names)<={"propext","Classical.choice","Quot.sound"},"Unapproved axiom");found[name]=names
    for name in case["endpoints"]:
        g.need(name in found,"Missing endpoint axioms "+name);g.need(name.split(".")[-1] in audit.read_text(),"Missing imported endpoint type audit "+name)
    result.update(status="PASS_STRICT_REPLAY_FULL_AUDIT",endpoint_axioms={n:found[n] for n in case["endpoints"]})
    target.chmod(0o444)
except BaseException as error:
    result.update(status="STOPPED_NO_ACCEPTANCE",error=str(error),error_type=type(error).__name__)
finally:
    elapsed=time.monotonic()-start;debit=math.ceil(budget["next_debit_seconds"]+elapsed)
    next_budget={**budget,"next_debit_seconds":debit,"next_remaining_seconds":19800-debit,"known_measured_subtotal_seconds":budget["known_measured_subtotal_seconds"]+elapsed,"cumulative_actual_elapsed_seconds":None,"previous_local_case":str(root),"previous_original_result":None}
    result.update(elapsed_from_setup_seconds=elapsed,budget_after=next_budget)
    g.save(root/"evidence/RESULT.json",result)
    next_budget["previous_original_result"]=g.pin(root/"evidence/RESULT.json");g.save(budget_path,next_budget)
print(json.dumps({"module":module,"status":result["status"],"elapsed":elapsed,"object":result.get("object"),"error":result.get("error")}),flush=True)
if result["status"]!="PASS_STRICT_REPLAY_FULL_AUDIT":raise SystemExit(1)
