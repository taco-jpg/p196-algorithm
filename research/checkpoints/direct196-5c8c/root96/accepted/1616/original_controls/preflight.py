"""Read-only exact126 readiness inspection; never execute Lean, checker, or accepted proofs."""
from pathlib import Path
import ast,hashlib,importlib.util,json,sys,traceback
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
sys.path.insert(0,str(W/"controls"))
spec=importlib.util.spec_from_file_location("fifteen_eight_preflight_common",W/"controls/common.py")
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
    runner=(W/"controls/run_sixteen_sixteen.py").read_text();inverse=runner
    for edit in reversed(delta["runner_changes"]):
        check(inverse.count(edit["after"])==1,"unique runner scope edit")
        inverse=inverse.replace(edit["after"],edit["before"],1)
    check(inverse==(W/"reference/runner.original.py").read_text(),"literal whole runner inverse")
    common=(W/"reference/common.original.template.py").read_text()
    for edit in delta["common_changes"]:
        check(common.count(edit["before"])==1,"unique common scope edit")
        common=common.replace(edit["before"],edit["after"],1)
    check(common==(W/"controls/common.py").read_text(),"complete common derivation")
    block=runner[runner.index("    try:\n     text=action"):runner.index("    except BaseException")].encode()
    c.exact(block,delta["complete_four_gate_block"])
    check(delta["complete_four_gate_block_unchanged"] is True,"four original gate bodies unchanged")
    oldruntime=(W/"reference/baseline_authority.original.py").read_text()
    oldruntime=oldruntime[oldruntime.index("    runtime=json.loads"):]
    c.exact(oldruntime.encode(),delta["runtime_authority_block"])
    check((W/"controls/baseline120_authority.py").read_bytes()==(W/"reference/baseline_authority.original.py").read_bytes() and delta["runtime_authority_block_unchanged"] is True,"complete baseline/runtime authority unchanged")
    check(c.C["historical_boundaries"]==dict(original84=84,active_original84=84,additional_historical=42,inherited_scoped_native_providers=0,original_historical_gate_count=3,historical_wall_seconds=1210,new_fourth_historical_gate_imputed=False,canonical_adoption_imputed=False),"historical qualifications preserved")
    check(len(c.P["providers"])==126 and len(c.NAMES)==1 and c.C["fixed_graph_count"]==127,"minimal126/127 graph counts")
    packet=json.loads((W/"input/source_packet/path_map.json").read_bytes())
    original=json.loads((W/"input/source_packet/dependency_plan.json").read_bytes())
    check(original["providers"]==c.P["providers"],"all original126 author provider records literal")
    check(original["provider_count"]==126 and original["p196_graph_nodes"]==127 and original["standard_runtime_roots"]==["Lean","Std"],"author graph scope exact")
    check(set(original["topological_order"])==set(c.P["topological_order"]),"same provider set under inherited order")
    order=json.loads((W/"input/source_packet/native_order.json").read_bytes())
    t=c.C["targets"][0];ot=order["targets"][0]
    check(len(order["targets"])==1 and ot["module"]==c.NAMES[0] and order["root_only_execution"] is True,"original singleton order exact")
    check((ot["full_theorems"],ot["predicate_signatures"],ot["predicate_body_checks"],ot["axiom_endpoints"])==(3,2,2,5),"original full3/two predicates/five prints exact")
    check(c.C["retained_acceptances"]=={} and all(n not in c.P["providers"] for n in ("P196.Direct196Overflow.BSixteenThirteenTripleReturn","P196.Direct196Overflow.BSixFourteenFourteenReturn","P196.Direct196Overflow.BSixteenSevenZeroReturn")),"literal private donors not runtime imports")
    check((W/"controls/baseline120_authority.py").read_bytes()==(W/"reference/baseline_authority.original.py").read_bytes(),"original120 and runtime authority byte-identical")
except BaseException:
    error=traceback.format_exc()
def rec(p):return dict(relative_path=str(p.relative_to(W)),bytes=p.stat().st_size,sha256=c.sha(p),git_blob=c.git(p.read_bytes()))
frozen_files=sorted(p for p in W.rglob("*") if p.is_file() and not p.is_symlink() and "__pycache__" not in p.parts and not str(p.relative_to(W)).startswith("stage/lib/") and p not in (W/"readiness.json",W/"path_map.json",W/"controls/manifest.json"))
report=dict(schema="p196.sixteen-sixteen-preflight.v2",
 status="PASS_READY_ROOT_ONLY_NATIVE" if error is None else "FAILED_READONLY_PREPARATION",
 passed=sum(x["passed"] for x in checks),failed=sum(not x["passed"] for x in checks),
 checks=checks,error=error,providers=126,graph_count=127,full_theorems=3,definition_signatures=2,
 definition_body_assertions=2,axiom_endpoints=5,new_planned_actions=4,native_actions=0,
 accepted_dependency_compilations=0,accepted_dependency_replays=0,historical_fourth_gate_imputed=False,
 canonical_adoption_imputed=False,checked_files=[rec(p) for p in frozen_files])
out=W/"readiness.json";assert not out.exists();out.write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({k:v for k,v in report.items() if k not in ("checks","checked_files")},indent=2))
if error:raise SystemExit(1)
