"""Check exact132-provider readiness without executing Lean, checker or a source peer."""
from pathlib import Path
import ast,hashlib,importlib.util,json,sys,traceback
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
sys.path.insert(0,str(W/"controls"))
checks=[]
def check(ok,message):
    checks.append(dict(check=message,passed=bool(ok)))
    if not ok:raise RuntimeError(message)
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest())
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
error=None;checked_files=[];checked_objects=[]
try:
    check(not (W/"stage/attempts").exists() and not (W/"stage/accepted.json").exists(),"new target uninvoked")
    check(not W.is_symlink() and not any(p.is_symlink() for p in W.rglob("*")),"owned context has no symbolic path")
    for p in sorted(list((W/"controls").glob("*.py"))+list(W.glob("*.py"))):
        ast.parse(p.read_text());check(True,"Python syntax "+str(p.relative_to(W)))
    spec=importlib.util.spec_from_file_location("fifth_one_preflight_common",W/"controls/common.py")
    c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c);c.need=check
    c.check_inputs()
    delta=json.loads((W/"controls/control_delta.json").read_bytes())
    pairs=(("common_changes","reference/common.original.template.py","controls/common.py"),("portable_authority_changes","reference/portable_authority.original.py","controls/portable_authority.py"),("runner_changes","reference/runner.original.py","controls/run_fifth_one_sixteen_thirteen.py"))
    for key,old_path,new_path in pairs:
        old=(W/old_path).read_text();selected=(W/new_path).read_text();forward=old
        for edit in delta[key]:
            check(forward.count(edit["before"])==1,"unique forward control edit "+key)
            forward=forward.replace(edit["before"],edit["after"],1)
        check(forward==selected,"complete forward control equality "+key)
        inverse=selected
        for edit in reversed(delta[key]):
            check(inverse.count(edit["after"])==1,"unique inverse control edit "+key)
            inverse=inverse.replace(edit["after"],edit["before"],1)
        check(inverse==old,"complete inverse control equality "+key)
    runner=(W/"controls/run_fifth_one_sixteen_thirteen.py").read_text()
    oldrunner=(W/"reference/runner.original.py").read_text()
    block=lambda x:x[x.index("    try:\n     text=action"):x.index("    except BaseException")].encode()
    check(block(runner)==block(oldrunner),"literal complete four-gate and acceptance block")
    c.exact(block(runner),delta["complete_four_gate_block"])
    check(delta["complete_four_gate_block_unchanged"] is True and delta["source_peer_rerun"] is False,"gate and peer execution boundaries")
    check(dig((W/"controls/baseline120_authority.py").read_bytes())["git_blob"]=="34d64bc706fdd15e83ae575e452e30949262e59e","literal baseline120 helper")
    check(dig((W/"controls/reference_gate_utility.py").read_bytes())["git_blob"]=="deed45c8ca9bcf6ae7815250c20e8e7b1945c673","literal gate utility")
    check(c.C["historical_boundaries"]==dict(original84=84,active_original84=84,additional_historical=43,inherited_scoped_native_providers=5,original_historical_gate_count=3,historical_wall_seconds=1210,new_fourth_historical_gate_imputed=False,canonical_adoption_imputed=False),"historical qualifications unchanged")
    check(len(c.P["providers"])==132 and len(c.NAMES)==1 and c.C["fixed_graph_count"]==133,"exact132/133 graph")
    cap=json.loads((W/"capsule_inputs.json").read_bytes())
    for row in cap["files"]:
        c.exact((W/row["relative_path"]).read_bytes(),row);check(True,"original capsule input "+row["relative_path"])
    capture=json.loads((W/"input/current_16138/capture.json").read_bytes())
    check(capture["status"]=="EXACT_ORIGINAL_RAW_BYTES_CAPTURED" and capture["raw_json_reconstructed"] is False and capture["native_actions"]==0,"current donor raw receipt capture")
    for row in capture["files"]:
        c.exact((W/row["captured"]["relative_path"]).read_bytes(),row["captured"])
        check({k:row["original"][k] for k in ("bytes","sha256","git_blob")}=={k:row["captured"][k] for k in ("bytes","sha256","git_blob")},"actual original receipt copied literally")
    excluded={"readiness.json","path_map.json","controls/manifest.json"}
    all_files=sorted(p for p in W.rglob("*") if p.is_file() and "__pycache__" not in p.parts and str(p.relative_to(W)) not in excluded)
    checked_files=[rec(p) for p in all_files if not str(p.relative_to(W)).startswith("stage/lib/")]
    checked_objects=[rec(p) for p in all_files if str(p.relative_to(W)).startswith("stage/lib/")]
    check(len(checked_objects)==132,"exact accepted object inventory recorded before seal")
except BaseException:
    error=traceback.format_exc()
report=dict(schema="p196.fifth-one132.portable-preflight.v1",status="PASS_READY_ROOT_ONLY_NATIVE" if error is None else "FAILED_READONLY_PREPARATION",
 passed=sum(x["passed"] for x in checks),failed=sum(not x["passed"] for x in checks),checks=checks,error=error,
 providers=132,graph_count=133,full_theorems=1,definition_signatures=1,definition_body_assertions=1,axiom_endpoints=2,new_planned_actions=4,
 source_peer_map="06d0f43573d0356e20cd66f82e835a5dc67b190a",source_peer_rerun=False,
 checked_files=checked_files,checked_objects=checked_objects,native_actions=0,accepted_dependency_compilations=0,accepted_dependency_replays=0,
 historical_fourth_gate_imputed=False,canonical_adoption_imputed=False)
out=W/"readiness.json";assert not out.exists(),"preserve prior readiness";out.write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({k:v for k,v in report.items() if k not in ("checks","checked_files","checked_objects")},indent=2))
if error:raise SystemExit(1)
