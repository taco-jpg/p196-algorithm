"""Read-only exact132 readiness inspection; no Lean or checker invocation."""
from pathlib import Path
import ast,hashlib,importlib.util,json,sys,traceback
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
sys.path.insert(0,str(W/'controls'))
spec=importlib.util.spec_from_file_location('six_ten_five_fourth_preflight_common',W/'controls/common.py')
c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
checks=[]
def check(ok,message):
    checks.append(dict(check=message,passed=bool(ok)))
    if not ok:raise RuntimeError(message)
c.need=check
error=None
try:
    check(not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists(),'new singleton scope uninvoked')
    for p in sorted((W/'controls').glob('*.py')):
        ast.parse(p.read_text());check(True,'Python syntax '+p.name)
    for n in ('prepare_recovery.py','preflight.py','seal_controls.py'):
        ast.parse((W/n).read_text());check(True,'Python syntax '+n)
    c.check_inputs()
    delta=json.loads((W/'controls/control_delta.json').read_bytes())
    runner=(W/'controls/run_six_ten_five_fourth.py').read_text();inverse=runner
    for edit in reversed(delta['runner_changes']):
        check(inverse.count(edit['after'])==1,'unique runner scope edit')
        inverse=inverse.replace(edit['after'],edit['before'],1)
    oldrunner=(W/'reference/runner.original.py').read_text()
    check(inverse==oldrunner,'whole runner exact inverse')
    block=runner[runner.index('    try:\n     text=action'):runner.index('    except BaseException')].encode()
    c.exact(block,delta['complete_four_gate_block'])
    check(delta['complete_four_gate_block_unchanged'] is True,'four original action bodies literal')
    template=(W/'controls/common.template.py').read_text()
    check(template.count('__CONFIG_SHA__')==1 and template.replace('__CONFIG_SHA__',c.sha(W/'controls/config.json'))==(W/'controls/common.py').read_text(),'complete selected common derived from frozen template')
    common=(W/'controls/common.py').read_text();oldcommon=(W/'reference/common.original.py').read_text()
    check(common[common.index('\ndef check_inputs'):]==oldcommon[oldcommon.index('\ndef check_inputs'):] and delta['shared_check_inputs_literal'] is True,'complete shared stage checks literal')
    for key,name in [('original_runner','reference/runner.original.py'),('selected_runner','controls/run_six_ten_five_fourth.py'),('original_common','reference/common.original.py'),('selected_common','controls/common.py'),('common_template','controls/common.template.py'),('provider_authority','controls/provider_authority.py'),('source_peer_binding','controls/source_peer.py')]:
        c.exact((W/name).read_bytes(),delta[key])
    import difflib
    check(delta['common_diff']==''.join(difflib.unified_diff(oldcommon.splitlines(True),common.splitlines(True),fromfile='original127/common.py',tofile='selected132/common.py')),'entire authority adaptation diff exact')
    check(delta['config_sha256']==c.sha(W/'controls/config.json'),'selected config pin exact')
    check(all(delta[k]==0 for k in ('provider_record_changes','accepted_dependency_rebuilds','accepted_dependency_replays','native_actions')),'no accepted tuple mutation or proof replay')
    author=json.loads((W/'input/source_packet/dependency_plan.json').read_bytes())
    joins=json.loads((W/'input/pending_parent_acceptance_join.json').read_bytes())
    selected=dict(author['accepted_providers']);selected.update({n:j['selected_row'] for n,j in joins.items()})
    check(c.P['providers']==selected and len(c.P['providers'])==132 and len(author['accepted_providers'])==130,'all130 frozen rows plus two actual parent records literal')
    check((c.C['fixed_graph_count'],len(c.NAMES),c.C['full_theorem_assertions'],c.C['definition_signatures'],c.C['definition_body_assertions'],c.C['axiom_endpoint_count'])==(133,1,4,2,2,6),'exact singleton full4/two-predicate/six endpoints')
    check(c.C['historical_boundaries']==dict(inherited_accepted_providers=130,additional_scoped_parents=2,inherited_baseline_qualifications_preserved=True,additional_original_historical_gate_records=5,historical_gate_count=3,historical_wall_seconds=1210,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False),'original130 qualifications plus two actual accepted parents retained')
    for n,t in zip(c.NAMES,c.C['targets']):
        check(n==t['module'],'new target order exact')
        p=author['target']
        for key in ('source','audit'):
            check({k:t[key][k] for k in ('bytes','sha256','git_blob')}=={k:p[key][k] for k in ('bytes','sha256','git_blob')},'complete selected '+key+' exact')
        check(t['full_theorem_assertions']==p['full_theorem_assertions'] and t['definition_signatures']==p['definition_signatures'] and t['definition_body_assertions']==p['definition_body_assertions'],'complete API count bound to author and independent peer')
    inherited=json.loads((W/'input/inherited13011/controls/config.json').read_bytes())
    check(inherited['historical_boundaries']['historical_fourth_gate_imputed'] is False,'original130 historical boundary unchanged')
    ready=json.loads((W/'input/runtime_readiness.json').read_bytes())
    check(ready['status']=='EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION' and ready['native_calls']==ready['provider_rebuilds']==ready['provider_replays']==0,'runtime inspection did not execute proof actions')
except BaseException:
    error=traceback.format_exc()
def rec(p):return dict(relative_path=str(p.relative_to(W)),bytes=p.stat().st_size,sha256=c.sha(p),git_blob=c.git(p.read_bytes()))
frozen_files=sorted(p for p in W.rglob('*') if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and not str(p.relative_to(W)).startswith('stage/lib/') and p not in (W/'readiness.json',W/'path_map.json',W/'controls/manifest.json'))
report=dict(schema='p196.6105fourth.exact132-preflight.v1',status='PASS_READY_ROOT_ONLY_NATIVE' if error is None else 'FAILED_READONLY_PREPARATION',passed=sum(x['passed'] for x in checks),failed=sum(not x['passed'] for x in checks),checks=checks,error=error,providers=132,graph_count=133,targets=1,full_theorems=4,definition_signatures=2,definition_body_assertions=2,axiom_endpoints=6,new_planned_actions=4,native_actions=0,accepted_dependency_compilations=0,accepted_dependency_replays=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False,checked_files=[rec(p) for p in frozen_files])
out=W/'readiness.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ('checks','checked_files')},indent=2))
if error:raise SystemExit(1)
