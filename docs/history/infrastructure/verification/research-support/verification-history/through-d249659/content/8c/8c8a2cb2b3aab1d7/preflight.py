"""Read-only exact131 readiness inspection; no Lean or checker invocation."""
from pathlib import Path
import ast,hashlib,importlib.util,json,sys,traceback
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
sys.path.insert(0,str(W/'controls'))
spec=importlib.util.spec_from_file_location('eight_nine_four_nine_preflight_common',W/'controls/common.py')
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
    runner=(W/'controls/run_eight_nine_four_nine.py').read_text();inverse=runner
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
    for key,name in [('original_runner','reference/runner.original.py'),('selected_runner','controls/run_eight_nine_four_nine.py'),('original_common','reference/common.original.py'),('selected_common','controls/common.py'),('common_template','controls/common.template.py'),('provider_authority','controls/provider_authority.py'),('source_peer_binding','controls/source_peer.py')]:
        c.exact((W/name).read_bytes(),delta[key])
    import difflib
    check(delta['common_diff']==''.join(difflib.unified_diff(oldcommon.splitlines(True),common.splitlines(True),fromfile='original127/common.py',tofile='selected131/common.py')),'entire authority adaptation diff exact')
    check(delta['config_sha256']==c.sha(W/'controls/config.json'),'selected config pin exact')
    check(delta['provider_record_changes']==1 and delta['accepted_provider_record_changes']==0 and all(delta[k]==0 for k in ('accepted_dependency_rebuilds','accepted_dependency_replays','native_actions')),'only pending2262 additive join; no accepted tuple mutation or replay')
    author=json.loads((W/'input/source_packet/dependency_plan.json').read_bytes())
    pending='P196.Direct196Overflow.BTwoTwoSixTwoObstruction'
    check(len(c.P['providers'])==131 and all(c.P['providers'][n]==r for n,r in author['providers'].items() if n!=pending),'all130 old complete provider records literal')
    add=json.loads((W/'input/accepted2262_addendum.json').read_bytes())
    check(add['original_row']==author['providers'][pending] and add['selected_row']==c.P['providers'][pending],'whole2262 additive binding exact')
    check((c.C['fixed_graph_count'],len(c.NAMES),c.C['full_theorem_assertions'],c.C['definition_signatures'],c.C['definition_body_assertions'],c.C['axiom_endpoint_count'])==(132,1,1,1,1,2),'exact singleton full1/predicate/two endpoints')
    check(c.C['historical_boundaries']==dict(inherited_accepted124=124,additional_original_three_gate_providers=4,additional_current_accepted_providers=3,cp162_original_gate_count=3,cp162_historical_wall_seconds=1210,duplicate_attempt011_disclosure_preserved=True,prior349_raw_records='LOST_NOT_RECONSTRUCTED',new349_reproduction_mathematical_credit=False,core1018_other_target_status_not_inferred=True,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False),'all inherited and additional historical qualifications exact')
    for n,t in zip(c.NAMES,c.C['targets']):
        check(n==t['module'],'new target order exact')
        p=author['target']
        for key in ('source','audit'):
            check({k:t[key][k] for k in ('bytes','sha256','git_blob')}=={k:p[key][k] for k in ('bytes','sha256','git_blob')},'complete selected '+key+' exact')
        check(t['full_theorem_assertions']==p['full_theorem_assertions'] and t['definition_signatures']==p['definition_signatures'] and t['definition_body_assertions']==p['definition_body_assertions'],'complete API count bound to author and independent peer')
    for name,expected in [('provider_authority.py','5b04f1097656b25f5d9b12a327b981afe123fdf4'),('portable_authority.py','f874970dbe95e02014d6f545cd431ceb4ca8f9f5'),('baseline120_authority.py','34d64bc706fdd15e83ae575e452e30949262e59e')]:
        check(c.git((W/'input/inherited13911/controls'/name).read_bytes())==expected,'complete inherited authority helper literal '+name)
    ready=json.loads((W/'input/runtime_readiness.json').read_bytes())
    check(ready['status']=='EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION' and ready['native_calls']==ready['provider_rebuilds']==ready['provider_replays']==0,'runtime inspection did not execute proof actions')
except BaseException:
    error=traceback.format_exc()
def rec(p):return dict(relative_path=str(p.relative_to(W)),bytes=p.stat().st_size,sha256=c.sha(p),git_blob=c.git(p.read_bytes()))
frozen_files=sorted(p for p in W.rglob('*') if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and not str(p.relative_to(W)).startswith('stage/lib/') and p not in (W/'readiness.json',W/'path_map.json',W/'controls/manifest.json'))
report=dict(schema='p196.8949.exact131-preflight.v1',status='PASS_READY_ROOT_ONLY_NATIVE' if error is None else 'FAILED_READONLY_PREPARATION',passed=sum(x['passed'] for x in checks),failed=sum(not x['passed'] for x in checks),checks=checks,error=error,providers=131,graph_count=132,targets=1,full_theorems=1,definition_signatures=1,definition_body_assertions=1,axiom_endpoints=2,new_planned_actions=4,native_actions=0,accepted_dependency_compilations=0,accepted_dependency_replays=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False,checked_files=[rec(p) for p in frozen_files])
out=W/'readiness.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ('checks','checked_files')},indent=2))
if error:raise SystemExit(1)
