"""Read-only exact129-provider readiness check; no Lean/checker execution."""
from pathlib import Path
import ast,hashlib,importlib.util,json,sys,traceback
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
sys.path.insert(0,str(W/'controls'))
spec=importlib.util.spec_from_file_location('sixteen_thirteen_preflight_common',W/'controls/common.py')
c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
checks=[]
def check(ok,message):
    checks.append(dict(check=message,passed=bool(ok)))
    if not ok:raise RuntimeError(message)
c.need=check
error=None
try:
    check(not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists(),'new target scope uninvoked')
    for p in sorted((W/'controls').glob('*.py')):ast.parse(p.read_text());check(True,'Python syntax '+p.name)
    c.check_inputs()
    retry=json.loads((W/'input/namespace_control_derivation.json').read_bytes())
    for name,old_name,key in (('prepare_recovery.py','reference/prepare.original.py','prepare_changes'),('controls/source_peer.py','reference/source_peer.readiness_v2.py','source_peer_changes')):
        text=(W/old_name).read_text()
        for edit in retry[key]:
            check(text.count(edit['before'])==1,'unique namespace adapter edit '+name)
            text=text.replace(edit['before'],edit['after'],1)
        check(text==(W/name).read_text(),'whole namespace adapter inverse '+name)
    check(c.git((W/'reference/source_peer.readiness_v2.py').read_bytes())=='7fc9b1855a425e0b1ed3e6dedca5649faaf623a2','observed empty-list readiness correction retained')
    delta=json.loads((W/'controls/control_delta.json').read_bytes())
    runner=(W/'controls/run_sixteen_thirteen_eight_plus.py').read_text();inverse=runner
    for edit in reversed(delta['runner_changes']):
        check(inverse.count(edit['after'])==1,'unique runner scope edit');inverse=inverse.replace(edit['after'],edit['before'],1)
    check(inverse==Path(delta['original_runner']['path']).read_text(),'literal whole runner inverse')
    common=Path(delta['original_common']['path']).read_text()
    for edit in delta['common_changes']:
        check(common.count(edit['before'])==1,'unique common scope edit');common=common.replace(edit['before'],edit['after'],1)
    check(common==(W/'controls/common.py').read_text(),'complete common derivation exact')
    baseline=(W/'reference/baseline_authority.original.py').read_text()
    for edit in delta['baseline_authority_changes']:
        check(baseline.count(edit['before'])==1,'unique baseline authority adaptation');baseline=baseline.replace(edit['before'],edit['after'],1)
    check(baseline==(W/'controls/baseline120_authority.py').read_text(),'complete original120 authority derivation exact')
    block=runner[runner.index('    try:\n     text=action'):runner.index('    except BaseException')].encode()
    c.exact(block,delta['complete_four_gate_block']);check(delta['complete_four_gate_block_unchanged'],'four original gate bodies unchanged')
    check(c.C['historical_boundaries']==dict(original84=84,active_original84=84,additional_historical=43,inherited_scoped_native_providers=2,original_historical_gate_count=3,historical_wall_seconds=1210,new_fourth_historical_gate_imputed=False,canonical_adoption_imputed=False),'historical authority qualifications unchanged')
    check(len(c.P['providers'])==129 and len(c.NAMES)==1 and c.C['fixed_graph_count']==130,'minimal fixed graph counts')
except BaseException:
    error=traceback.format_exc()
report=dict(schema='p196.sixteen-thirteen-eight-plus-namespace-preflight.v3',status='PASS_READY_ROOT_ONLY_NATIVE' if error is None else 'FAILED_READONLY_PREPARATION',passed=sum(x['passed'] for x in checks),failed=sum(not x['passed'] for x in checks),checks=checks,error=error,providers=129,graph_count=130,full_theorems=2,definition_signatures=2,definition_body_assertions=2,axiom_endpoints=4,new_planned_actions=4,native_actions=0,accepted_dependency_compilations=0,accepted_dependency_replays=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False)
out=W/'readiness.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='checks'},indent=2))
if error:raise SystemExit(1)
