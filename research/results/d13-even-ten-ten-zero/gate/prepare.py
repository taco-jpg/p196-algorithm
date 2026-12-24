from pathlib import Path
import ast,copy,difflib,hashlib,json,runpy
ROOT=Path("/tmp/p196_d13_x07_even_ten_ten_zero01")
OLD=Path("/tmp/p196_d13_shared_predecessor01")
SEED=Path("/tmp/p196_d13_even_small_jump_seed01")
BASE=Path("/tmp/p196_d13_boundary_recovery_1345")
MOD="P196.UniformSixRelaxationProbe.EvenTenTenZeroTurn"
DEP="P196.UniformSixRelaxationProbe.SharedPredecessorWindow"
SS="ee32c6e1b1a6429e891ee41ae6f374b96c2b435fde2b790fb6aac5e05d2bf792"
DS="cd071f1df7f1acd0a3fc51d099aa4520dabad50cc0a9f5a657601a2702725def"
DO="e56ef865a15a43e59fe964bd56ee0d8342b3012919b8b189a4d937a1754f858c"
MH="cf6aff30b8256eeff5e045bc8456b23744202f37a39560a956fdec2913db33bc"
TH="492d7b1f759a7b2e7de6403176c1bec9f1ce8e9a7a1982beb283e148fef32573"
ENDS=["supported_ten_ten_zero","even_ten_ten_zero_bounds","first228_even_ten_ten_zero_bounds"]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def put(p,b):
 assert not p.exists(),str(p)
 with p.open("xb") as f:f.write(b.encode() if isinstance(b,str) else b)
def js(v):return json.dumps(v,indent=2)+"\n"
assert sha(ROOT/"EvenTenTenZeroTurn.lean")==SS
assert not (ROOT/"attempt01").exists()
old=json.loads((OLD/"config.json").read_text())
raw=json.loads((OLD/"attempt01/strict-object-verification.json").read_text())
target=json.loads((OLD/"attempt01/target-0.json").read_text())
assert sha(OLD/"attempt01/strict-object-verification.json")==MH
assert sha(OLD/"attempt01/target-0.json")==TH
assert raw["status"]=="passed" and target==raw["targets"][DEP]
assert target["status"]=="passed" and target["stage"]=="complete"
assert target["source_unchanged"] and target["object_unchanged"] and target["strict_object_and_replayed_object_identical"]
assert sha(OLD/"config.json")==raw["config_sha256"]
assert old["modules"]==raw["context"]["modules"] and len(old["modules"])==130
assert target["source_sha256"]==DS and target["object_sha256"]==DO
helper0=(OLD/"accepted_helpers.py").read_text()
api0=runpy.run_path(str(OLD/"accepted_helpers.py"))
for phase in ["build","replay","endpoint_audit"]:
 a=target[phase]
 assert a["status"]=="passed" and a["exit_code"]==0 and not a["wall_timeout"]
 log=OLD/"attempt01"/(a["name"]+".log")
 assert sha(log)==a["log_sha256"]
 if phase!="replay":assert api0["audit_axioms"](log.read_text(),target["endpoints"])==target["axioms"]
dep=old["targets"][DEP]
for kind,want in [("source",DS),("object",DO)]:assert sha(OLD/"attempt01/payload"/dep[kind])==want
assert (OLD/"attempt01/payload"/dep["object"]).stat().st_size==1001232
helper=helper0
for name,value in [("TARGET_SOURCE_PINS",{MOD:SS}),("TARGET_ENDPOINTS",{MOD:ENDS})]:
 n=next(n for n in ast.parse(helper).body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets))
 helper=helper.replace(ast.get_source_segment(helper,n),name+" = "+json.dumps(value),1)
for a,b in [
 ("assert len(modules) == c['verified_dependency_count'] == 130","assert len(modules) == c['verified_dependency_count'] == 131"),
 ("assert len(reached) == c['target_reachable_project_dependency_count'] == 117","assert len(reached) == c['target_reachable_project_dependency_count'] == 118")]:
 assert helper.count(a)==1
 helper=helper.replace(a,b,1)
def funcs(s):return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
f0,f1=funcs(helper0),funcs(helper)
for n in f0:
 if n!="validate_plan":assert f0[n]==f1[n],n
assert f1["validate_plan"].replace("== 131","== 130").replace("== 118","== 117")==f0["validate_plan"]
put(ROOT/"accepted_helpers.py",helper)
c=copy.deepcopy(old)
c["branch"]="research/d13-even-ten-ten-zero"
c["parent_commit"]="d905ea070fc8f8a5e812ca84d95923c7770ee715"
c["target_order"]=[MOD]
src="sources/"+MOD.replace(".","/")+".lean"
obj="lib/"+MOD.replace(".","/")+".olean"
c["targets"]={MOD:{"source":src,"source_sha256":SS,"object":obj,"imports":[DEP],"endpoints":[MOD.removeprefix("P196.")+"."+n for n in ENDS],"new_compilation":True}}
c["modules"][DEP]={"source":dep["source"],"source_sha256":DS,"object":dep["object"],"object_sha256":DO,"imports":dep["imports"],"new_compilation":False,"status":"EXISTING_VERIFIED_EXACT_PAIR_REUSED","native_master_sha256":MH,"native_target_sha256":TH,"accepted_commit":c["parent_commit"]}
c["verified_dependency_count"]=131
c["files"][dep["object"]]={"sha256":DO,"bytes":1001232}
c["files"][src]={"sha256":SS,"bytes":4371}
c["new_sources"]={src:c["files"][src]}
c["target_reachable_project_dependencies"]=sorted(old["target_reachable_project_dependencies"]+[DEP])
c["target_reachable_project_dependency_count"]=118
c["controller_sha256"]=sha(ROOT/"accepted_helpers.py")
c["scope"]="Actual even10,10,0 forces next8..10; generic Fields and original First228."
c["preparation"]={"source_blob":"dc9814326913b97aea48f429ec7d6533b9be8ea7","source_review_blob":"39f6abd78366094462a1b5ce3bd7aae0d80e4a59","source_review_sha256":"3696ab8b21245c3cb24cad38767cf0d265e63002f74dbbb9df9ea28b749d4cdf","claim":8036346507,"accepted130_modules_unchanged":True,"collector_source_sha256":DS,"collector_object_sha256":DO,"collector_master_sha256":MH,"collector_target_sha256":TH}
assert {n:c["modules"][n] for n in old["modules"]}==old["modules"]
put(ROOT/"config.json",js(c))
driver0=(SEED/"verify.py").read_text()
driver=driver0.replace(str(SEED),str(ROOT))
driver=driver.replace(sha(SEED/"accepted_helpers.py"),sha(ROOT/"accepted_helpers.py"))
driver=driver.replace(sha(SEED/"config.json"),sha(ROOT/"config.json"))
tree=ast.parse(driver)
tr=next(n for n in tree.body if isinstance(n,ast.Try))
node=next(n for n in tr.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=="leaves" for t in n.targets))
before=ast.get_source_segment(driver,node)
after="leaves=[\n      ("+repr(DEP)+",Path("+repr(str(OLD/"attempt01"))+"),Path("+repr(str(OLD/"config.json"))+"),"+repr(MH)+","+repr(TH)+")]"
driver=driver.replace(before,after,1)
a='assert len(old["modules"])==(132 if name=="P196.UniformSixRelaxationProbe.NinePairBoundary" else 130)'
assert driver.count(a)==1
driver=driver.replace(a,'assert len(old["modules"])==130',1)
a='raw=json.loads(master_path.read_text()); target=json.loads(target_path.read_text())'
assert driver.count(a)==1
driver=driver.replace(a,a+'\n        assert sha(oldpins)==raw["config_sha256"]\n        assert old["modules"]==raw["context"]["modules"]\n        assert target["endpoints"]==old["targets"][name]["endpoints"]',1)
driver=driver.replace('EvenSmallJumpSeed.lean','EvenTenTenZeroTurn.lean')
assert driver.count('"source_object_pairs":133')==1 and driver.count('"project_reachable":120')==1
driver=driver.replace('"source_object_pairs":133','"source_object_pairs":131').replace('"project_reachable":120','"project_reachable":118')
ast.parse(driver)
put(ROOT/"verify.py",driver)
put(ROOT/"helper_from_collector.diff","".join(difflib.unified_diff(helper0.splitlines(True),helper.splitlines(True),fromfile="accepted_collector_helper",tofile="new_target_helper")))
put(ROOT/"driver_from_seed.diff","".join(difflib.unified_diff(driver0.splitlines(True),driver.splitlines(True),fromfile="accepted_seed_driver",tofile="new_target_driver")))
api=runpy.run_path(str(ROOT/"accepted_helpers.py"))
def member_path(member):
 if member==src:return ROOT/"EvenTenTenZeroTurn.lean"
 if member in [dep["source"],dep["object"]]:return OLD/"attempt01/payload"/member
 return BASE/"payload"/member
api["validate_plan"](c,lambda r:member_path(r).read_bytes())
for member,b in c["files"].items():
 p=member_path(member)
 assert p.is_file() and not p.is_symlink(),str(p)
 assert sha(p)==b["sha256"],member
 assert b["bytes"] is None or p.stat().st_size==b["bytes"],member
for k,p in [("COMPILER_SHA",Path("/workspace/scratch/3bf3583add39/p196_runtime/installed/lean-4.19.0-linux/bin/lean")),("CHECKER_SHA",Path("/workspace/scratch/3bf3583add39/p196_runtime/installed/bin/lean4checker"))]:
 assert sha(p)==api[k]
restore=json.loads((BASE/"RESTORE.json").read_text())
assert restore["status"]=="EXACT_ACCEPTED130_CONTEXT_RESTORATION_PASS"
assert len(restore["files"])==438
pins={n:{"sha256":sha(ROOT/n),"bytes":(ROOT/n).stat().st_size} for n in ["EvenTenTenZeroTurn.lean","accepted_helpers.py","config.json","verify.py","helper_from_collector.diff","driver_from_seed.diff","prepare.py"]}
report={"status":"PREPARED_EXACT131_CONTEXT_SINGLE_TARGET_NOT_RUN","root":str(ROOT),"module":MOD,"source_sha256":SS,"source_pins":pins,"accepted130_modules_unchanged":True,"rehashed_input_files":len(c["files"]),"accepted_pairs":131,"reachable_project_dependencies":118,"collector":{"source_sha256":DS,"object_sha256":DO,"master_sha256":MH,"target_sha256":TH,"config_sha256":sha(OLD/"config.json"),"publication_commit":c["parent_commit"],"actual_actions_all_passed":True,"new_compile_or_replay":False},"core_helper_functions_unchanged":sorted(n for n in f0 if n!="validate_plan"),"validate_plan_changes":"Only exact dependency counts130->131 and117->118.","driver_changes":"Single Collector hydration replaces the three accepted Seed leaves; target/path/hash/count metadata updated. Additional guards bind old config hash, old context module map and audit endpoint list to the exact raw receipt.","resource_limits":{"cpu":5,"LEAN_NUM_THREADS":1,"address_space_bytes":8*1024**3,"cpu_seconds":1200,"wall_seconds":1210},"old_module_compilations":0,"old_module_replays":0,"new_target_compilations":0,"launch":["taskset","-c","5","python",str(ROOT/"verify.py")],"branch":c["branch"],"parent_commit":c["parent_commit"],"P196":"UNDECIDED"}
put(ROOT/"PREPARED.json",js(report))
print(js(report),flush=True)
