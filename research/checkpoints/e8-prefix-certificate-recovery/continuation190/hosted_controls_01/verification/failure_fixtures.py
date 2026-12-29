"""Control-flow fixtures only: no Lean invocation, Git call, or mathematical credit."""
from pathlib import Path
import ast,hashlib,json,os,shutil,signal,subprocess,sys,tempfile,resource,types
BASE=Path("/workspace/scratch/e8e69f9d0f3e/p196-hosted-staging")
def selected(path,names,ns):
    tree=ast.parse(path.read_text())
    exec(compile(ast.Module(body=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),str(path),"exec"),ns)
names={"digest","file_hash","git_hash","pin","save","common_paths","pid_start_ticks","cleanup_module","preserve_unaccepted_object","all_diagnostics","publish_or_retain","run"}
with tempfile.TemporaryDirectory(prefix="p196-control-fixture-",dir=BASE) as tmp:
    root=Path(tmp)
    ns={"Path":Path,"hashlib":hashlib,"json":json,"os":os,"shutil":shutil,"signal":signal,"subprocess":subprocess,"sys":sys,"ROOT":root,"GROUP":"CONTROL_FIXTURE","PLAN":{"allowed_axioms":["propext","Classical.choice","Quot.sound"]}}
    selected(BASE/"controller03.py",names,ns)
    rows=[]
    for short in ["FixtureBad","FixtureNext"]:
        module="P196."+short;relative="P196/"+short+".lean";body=b"-- control-flow fixture, never passed to Lean\n"
        src=root/"sources"/relative;src.parent.mkdir(parents=True,exist_ok=True);src.write_bytes(body)
        inp=root/"input_sources"/relative;inp.parent.mkdir(parents=True,exist_ok=True);inp.write_bytes(body)
        rows.append({"module":module,"short":short,"relative":relative,"source_pin":ns["pin"](body),"endpoints":[]})
    ns["ROWS"]=rows
    ns["save"](root/"RESTORE_RECEIPT.json",{"files":[]})
    ns["save"](root/"NATIVE_PLAN.json",{"modules":rows})
    gate=root/"controls/gate.py";gate.parent.mkdir()
    gate.write_text("""import argparse,hashlib,json,os,pathlib,sys
p=argparse.ArgumentParser();p.add_argument('--plan');p.add_argument('--start',type=int);p.add_argument('--count');p.add_argument('--attempt');p.add_argument('--cpu-index');a=p.parse_args()
root=pathlib.Path(os.environ['P196_ROOT']);plan=pathlib.Path(a.plan);row=json.loads(plan.read_text())['modules'][a.start];folder=root/'evidence'/row['short']/'hosted01';folder.mkdir(parents=True)
if a.start==0:
 obj=root/'objects'/(row['module'].replace('.','/')+'.olean');obj.parent.mkdir(parents=True,exist_ok=True);obj.write_bytes(b'NOT A LEAN OBJECT: diagnostic control fixture')
 (folder/'RESULT.json').write_text('{invalid json')
else:
 record={'module':row['module'],'source':row['source_pin'],'plan_sha256':hashlib.sha256(plan.read_bytes()).hexdigest(),'status':'STRICT_BUILD_FAILED_NO_ACCEPTANCE','stages':[]}
 (folder/'RESULT.json').write_text(json.dumps(record))
sys.exit(1)
""")
    calls=[]
    def fake_publish(label,paths,summary):
        calls.append(label)
        if len(calls)==1: raise RuntimeError("intentional publication fixture failure")
        if label=="FixtureNext": assert any(p.name=="FixtureBad.olean" and "diagnostic_objects" in str(p) for p in paths)
        return {}
    ns["publish"]=fake_publish
    try: ns["run"]()
    except SystemExit as e: assert e.code==1
    summary=json.loads((root/"SUMMARY.json").read_text())
    assert [x["status"] for x in summary["results"]]==["NATIVE_EXCEPTION_NO_ACCEPTANCE","STRICT_BUILD_FAILED_NO_ACCEPTANCE"]
    assert calls==["FixtureBad","FixtureNext","complete"]
    diagnostic=summary["results"][0]["diagnostic_object"]
    assert diagnostic["provider_admitted"] is False
    assert (root/diagnostic["relative"]).read_bytes()==b"NOT A LEAN OBJECT: diagnostic control fixture"
    assert not (root/"new_objects").exists()
    assert summary["complete"] is True
    print("PARSE_FAILURE_RETAINS_OBJECT_AND_CONTINUES_INDEPENDENT_MODULE: PASS")
    print("PUBLICATION_FAILURE_RETAINS_PRIOR_DIAGNOSTICS_FOR_NEXT_SNAPSHOT: PASS")
with tempfile.TemporaryDirectory(prefix="p196-process-fixture-",dir=BASE) as tmp:
    root=Path(tmp);folder=root/"Fixture"/"attempt";folder.mkdir(parents=True)
    ns={"Path":Path,"hashlib":hashlib,"json":json,"os":os,"resource":resource,"signal":signal,"subprocess":subprocess,"time":__import__("time"),"args":types.SimpleNamespace(cpu_index=0)}
    selected(BASE/"gate02.py",{"sha","save","before_exec","run_stage"},ns)
    actual_save=ns["save"];captured={}
    def interrupted_save(path,data):
        if data.get("pid"):
            captured["pid"]=data["pid"]
            raise OSError("intentional receipt-write fixture failure")
        actual_save(path,data)
    ns["save"]=interrupted_save
    try: ns["run_stage"](folder,"strict-build",[sys.executable,"-c","import time;time.sleep(10)"],root,os.environ.copy())
    except OSError: pass
    else: raise AssertionError("fixture did not interrupt")
    assert "pid" in captured
    try: os.kill(captured["pid"],0)
    except ProcessLookupError: pass
    else: raise AssertionError("owned child survived stage exception")
    print("STAGE_RECEIPT_EXCEPTION_KILLS_OWN_CHILD_PROCESS_GROUP: PASS")
print("NO_LEAN_EXECUTED; NO_GIT_API_CALLED; MATHEMATICAL_ACCEPTANCE=0")
