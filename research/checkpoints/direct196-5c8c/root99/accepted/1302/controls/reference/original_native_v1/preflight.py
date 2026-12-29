"""Read-only exact127 readiness inspection; never execute Lean, checker, or accepted proofs."""
from pathlib import Path
import ast,hashlib,importlib.util,json,sys,traceback
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
sys.path.insert(0,str(W/"controls"))
spec=importlib.util.spec_from_file_location("thirteen_zero_two_preflight_common",W/"controls/common.py")
c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
checks=[]
def check(ok,message):
    checks.append(dict(check=message,passed=bool(ok)))
    if not ok:raise RuntimeError(message)
c.need=check
error=None
try:
    check(not (W/"stage/attempts").exists() and not (W/"stage/accepted.json").exists(),"new target scope uninvoked")
    for p in sorted((W/"controls").glob("*.py")):
        ast.parse(p.read_text());check(True,"Python syntax "+p.name)
    for n in ("prepare_recovery.py","preflight.py","seal_controls.py"):
        ast.parse((W/n).read_text());check(True,"Python syntax "+n)
    c.check_inputs()
    delta=json.loads((W/"controls/control_delta.json").read_bytes())
    runner=(W/"controls/run_thirteen_zero_two.py").read_text();inverse=runner
    for edit in reversed(delta["runner_changes"]):
        check(inverse.count(edit["after"])==1,"unique runner scope edit")
        inverse=inverse.replace(edit["after"],edit["before"],1)
    check(inverse==(W/"reference/runner.original.py").read_text(),"literal whole runner inverse")
    common=(W/"reference/common.original.py").read_text()
    for edit in delta["common_changes"]:
        check(common.count(edit["before"])==1,"unique common scope edit")
        common=common.replace(edit["before"],edit["after"],1)
    check(common==(W/"controls/common.py").read_text(),"complete common derivation")
    block=runner[runner.index("    try:\n     text=action"):runner.index("    except BaseException")].encode()
    c.exact(block,delta["complete_four_gate_block"])
    check(delta["complete_four_gate_block_unchanged"] is True,"four original gate bodies unchanged")
    check((W/"controls/baseline120_authority.py").read_bytes()==(W/"reference/baseline_authority.original.py").read_bytes() and delta["baseline_runtime_authority_unchanged"] is True,"complete baseline/runtime authority unchanged")
    check((W/"controls/portable126_authority.py").read_bytes()==(W/"reference/portable126_authority.original.py").read_bytes() and delta["portable126_authority_unchanged"] is True,"complete126 authority unchanged")
    check((W/"controls/portable_authority.py").read_bytes()==(W/"reference/portable127_authority.original.py").read_bytes() and delta["portable127_authority_unchanged"] is True,"complete original127 provider authority unchanged")
    check(c.C["historical_boundaries"]==dict(original84=84,active_original84=84,additional_historical=42,inherited_scoped_native_providers=1,original_historical_gate_count=3,historical_wall_seconds=1210,new_fourth_historical_gate_imputed=False,canonical_adoption_imputed=False),"historical qualifications preserved")
    check(len(c.P["providers"])==127 and len(c.NAMES)==1 and c.C["fixed_graph_count"]==128,"minimal127/128 graph counts")
    packet=json.loads((W/"input/source_packet/packet_map.json").read_bytes())
    plan=json.loads((W/"input/source_packet/dependency_plan.json").read_bytes())
    base=json.loads((W/"input/accepted126.json").read_bytes())
    donor="P196.Direct196Overflow.BSixteenSixteenReturn"
    check(plan["providers"]==c.P["providers"] and plan["topological_order"]==c.P["topological_order"],"all127 author provider records and exact order literal")
    check({n:v for n,v in c.P["providers"].items() if n!=donor}==base["providers"],"all126 accepted provider records literal")
    c.exact((W/"input/accepted126.json").read_bytes(),plan["base_provider_selection"])
    check((plan["provider_count"],plan["p196_node_count"],plan["standard_roots"])==(127,128,["Lean","Std"]),"author graph exact")
    check(plan["full_graph_order"]==plan["topological_order"]+list(c.NAMES),"complete graph order exact")
    t=c.C["targets"][0];pt=plan["target"]
    check(t["module"]==pt["module"]==c.NAMES[0] and t["imports"]==pt["imports"],"one exact Root target")
    for key in ("source","audit"):
        check({k:t[key][k] for k in ("bytes","sha256","git_blob")}=={k:pt[key][k] for k in ("bytes","sha256","git_blob")},"selected "+key+" literal")
    for key in ("theorem_endpoints","definition_endpoints","full_theorem_assertions","definition_signatures","definition_body_assertions"):
        check(t[key]==pt[key],"complete selected "+key+" exact")
    check((pt["full_theorem_assertions"],pt["definition_signatures"],pt["definition_body_assertions"],pt["axiom_endpoint_count"])==(3,0,0,3),"full3/no predicates/three prints exact")
    check(set(c.C["retained_acceptances"])=={donor},"only actual accepted1616 added as scoped supplier")
    check(packet["status"]=="SOURCE_ONLY_NATIVE_UNCALLED" and len(packet["payloads"])==5,"complete uninvoked author packet")
    check(all(delta[k]==0 for k in ("provider_record_changes","accepted_dependency_rebuilds","accepted_dependency_replays","native_actions")),"no provider edit or proof execution")
except BaseException:
    error=traceback.format_exc()
def rec(p):return dict(relative_path=str(p.relative_to(W)),bytes=p.stat().st_size,sha256=c.sha(p),git_blob=c.git(p.read_bytes()))
frozen_files=sorted(p for p in W.rglob("*") if p.is_file() and not p.is_symlink() and "__pycache__" not in p.parts and not str(p.relative_to(W)).startswith("stage/lib/") and p not in (W/"readiness.json",W/"path_map.json",W/"controls/manifest.json"))
report=dict(schema="p196.thirteen-zero-two-preflight.v1",
 status="PASS_READY_ROOT_ONLY_NATIVE" if error is None else "FAILED_READONLY_PREPARATION",
 passed=sum(x["passed"] for x in checks),failed=sum(not x["passed"] for x in checks),
 checks=checks,error=error,providers=127,graph_count=128,full_theorems=3,definition_signatures=0,
 definition_body_assertions=0,axiom_endpoints=3,new_planned_actions=4,native_actions=0,
 accepted_dependency_compilations=0,accepted_dependency_replays=0,historical_fourth_gate_imputed=False,
 canonical_adoption_imputed=False,checked_files=[rec(p) for p in frozen_files])
out=W/"readiness.json";assert not out.exists();out.write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({k:v for k,v in report.items() if k not in ("checks","checked_files")},indent=2))
if error:raise SystemExit(1)
