"""Read-only selected44 readiness and exact129 authority; no native calls."""
from pathlib import Path
import ast,hashlib,importlib.util,json,sys,traceback
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
sys.path.insert(0,str(W/'controls'))
spec=importlib.util.spec_from_file_location('selected44_preflight_common',W/'controls/common.py')
c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
checks=[]
def check(ok,message):
    checks.append(dict(check=message,passed=bool(ok)))
    if not ok:raise RuntimeError(message)
c.need=check
error=None
try:
    check(not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists(),'fresh selected44 target uninvoked')
    for p in sorted((W/'controls').glob('*.py')):ast.parse(p.read_text());check(True,'Python syntax '+p.name)
    for name in ('prepare_recovery.py','preflight.py','seal_controls.py'):ast.parse((W/name).read_text());check(True,'Python syntax '+name)
    c.check_inputs()
    delta=json.loads((W/'controls/control_delta.json').read_bytes())
    runner=(W/'controls/run_four_four_selected.py').read_text();inverse=runner
    for edit in reversed(delta['runner_changes']):
        check(inverse.count(edit['after'])==1,'unique runner metadata edit')
        inverse=inverse.replace(edit['after'],edit['before'],1)
    check(inverse==(W/'reference/runner.original.py').read_text(),'whole runner exact inverse')
    common=(W/'reference/common.original.py').read_text()
    for edit in delta['common_changes']:
        check(common.count(edit['before'])==1,'unique common scope edit')
        common=common.replace(edit['before'],edit['after'],1)
    check(common==(W/'controls/common.py').read_text(),'whole common metadata adaptation')
    block=runner[runner.index('    try:\n     text=action'):runner.index('    except BaseException')].encode()
    c.exact(block,delta['complete_four_gate_block'])
    check(delta['complete_four_gate_block_unchanged'] is True,'literal unchanged four action bodies')
    check(c.pin(W/'controls/portable127_authority.py')['git_blob']=='292d75050f09ed19b57eb7dbd2d1e1222ac4897f','complete original127 authority helper literal')
    for k,p in [('original_runner','reference/runner.original.py'),('selected_runner','controls/run_four_four_selected.py'),('original_common','reference/common.original.py'),('selected_common','controls/common.py'),('original127_authority_helper','controls/portable127_authority.py'),('new129_authority_wrapper','controls/portable_authority.py'),('source_peer','controls/source_peer.py')]:c.exact((W/p).read_bytes(),delta[k])
    check(all(delta[k]==0 for k in ('original127_provider_record_changes','accepted_dependency_rebuilds','accepted_dependency_replays','native_actions')),'zero provider mutation/rebuild/replay')
    base=json.loads((W/'input/base127_providers.json').read_bytes())
    check(len(c.P['providers'])==129 and all(c.P['providers'][n]==p for n,p in base['providers'].items()),'all127 inherited complete records literal')
    check((len(c.NAMES),c.C['fixed_graph_count'],c.C['full_theorem_assertions'],c.C['definition_signatures'],c.C['definition_body_assertions'],c.C['axiom_endpoint_count'])==(1,130,2,1,1,3),'exact129/130 full2 plus predicate scope')
    check(set(c.C['retained_acceptances'])=={'P196.Direct196Overflow.BSixteenSixteenReturn','P196.Direct196Overflow.BFourFourZeroTwoReturn','P196.Direct196Overflow.BThirteenZeroTwoExclusion'},'only three actually accepted scoped suppliers')
    check(c.C['historical_boundaries']==dict(original84=84,active_original84=84,additional_historical=42,inherited_scoped_native_providers=3,original_historical_gate_count=3,historical_wall_seconds=1210,new_fourth_historical_gate_imputed=False,canonical_adoption_imputed=False),'all historical qualification literal')
except BaseException:
    error=traceback.format_exc()
def rec(p):return dict(relative_path=str(p.relative_to(W)),bytes=p.stat().st_size,sha256=c.sha(p),git_blob=c.git(p.read_bytes()))
files=sorted(p for p in W.rglob('*') if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and not str(p.relative_to(W)).startswith('stage/lib/') and p not in (W/'readiness.json',W/'path_map.json',W/'controls/manifest.json'))
report=dict(schema='p196.selected44.exact129-preflight.v1',status='PASS_READY_ROOT_ONLY_NATIVE' if error is None else 'FAILED_READONLY_PREPARATION',passed=sum(x['passed'] for x in checks),failed=sum(not x['passed'] for x in checks),checks=checks,error=error,providers=129,graph_count=130,targets=1,full_theorems=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoints=3,new_planned_actions=4,native_actions=0,accepted_dependency_compilations=0,accepted_dependency_replays=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False,checked_files=[rec(p) for p in files])
out=W/'readiness.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ('checks','checked_files')},indent=2))
if error:raise SystemExit(1)
