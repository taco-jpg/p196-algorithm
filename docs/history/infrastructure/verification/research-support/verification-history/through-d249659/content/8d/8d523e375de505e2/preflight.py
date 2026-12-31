"""Read-only thin clock readiness; exact128 accepted providers, no Lean/checker invocation."""
from pathlib import Path
import ast,difflib,importlib.util,json,sys,traceback
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
sys.path.insert(0,str(W/'controls'))
spec=importlib.util.spec_from_file_location('thin_clock_preflight_common',W/'controls/common.py')
c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
checks=[]
def check(ok,message):
    checks.append(dict(check=message,passed=bool(ok)))
    if not ok:raise RuntimeError(message)
c.need=check
error=None
try:
    check(not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists() and not (W/'stage/completion.json').exists(),'fresh thin singleton uninvoked')
    check(not W.is_symlink() and not any(p.is_symlink() for p in W.rglob('*')),'owned preparation contains no symlink')
    for p in sorted((W/'controls').glob('*.py')):
        ast.parse(p.read_text());check(True,'Python syntax '+p.name)
    for name in ('prepare_recovery.py','preflight.py','seal_controls.py'):
        ast.parse((W/name).read_text());check(True,'Python syntax '+name)
    c.check_inputs()
    delta=json.loads((W/'controls/control_delta.json').read_bytes())
    derivation=json.loads((W/'reference/runner_edits.json').read_bytes())
    runner=(W/'controls/run_thin.py').read_text();inverse=runner
    check(delta['schema']=='p196.boundary.thin-clock.control-delta.v1' and delta['runner_changes']==derivation['changes'] and len(delta['runner_changes'])==5,'five exact runner scope/metadata edits')
    for edit in reversed(delta['runner_changes']):
        check(inverse.count(edit['after'])==1,'unique runner inverse edit')
        inverse=inverse.replace(edit['after'],edit['before'],1)
    oldrunner=(W/'reference/runner.original.py').read_text()
    check(inverse==oldrunner,'whole runner inverse exact')
    block=lambda s:s[s.index('    try:\n     text=action'):s.index('    except BaseException')].encode()
    check(block(runner)==block(oldrunner),'four complete proof action bodies literal')
    c.exact(block(runner),delta['complete_four_gate_block']);c.exact(block(runner),derivation['complete_gate_block'])
    check(delta['complete_four_gate_body_literal'] is True and derivation['complete_four_gate_body_literal'] is True,'literal gate declaration')
    template=(W/'controls/common.template.py').read_text();common=(W/'controls/common.py').read_text()
    check(template.count('__CONFIG_SHA__')==1 and template.replace('__CONFIG_SHA__',c.sha(W/'controls/config.json'))==common,'entire common derived from pinned template')
    oldcommon=(W/'reference/common.original.py').read_text()
    check(common[common.index('\ndef check_inputs'):]==oldcommon[oldcommon.index('\ndef check_inputs'):] and delta['shared_check_inputs_literal'] is True,'entire stage-input checker literal')
    for key,path in [('original_runner','reference/runner.original.py'),('selected_runner','controls/run_thin.py'),
                     ('original_common','reference/common.original.py'),('selected_common','controls/common.py'),
                     ('common_template','controls/common.template.py'),('provider_authority','controls/provider_authority.py'),
                     ('source_peer','controls/source_peer.py')]:
        c.exact((W/path).read_bytes(),delta[key])
    check(delta['common_diff']==''.join(difflib.unified_diff(oldcommon.splitlines(True),common.splitlines(True),fromfile='original_boundary/common.py',tofile='thin_clock/common.py')),'complete authority adaptation diff exact')
    check(delta['core_recompiled'] is False and delta['core_replayed'] is False and delta['native_actions']==0,'no accepted core proof work')
    D=W/'input/inherited_boundary';Q=W/'input/accepted_core'
    oldC=json.loads((D/'controls/config.json').read_bytes());oldP=json.loads((D/'input/providers.json').read_bytes())
    plan=json.loads((D/'input/source_packet/dependency_plan.json').read_bytes())
    check(len(oldP['providers'])==127 and all(c.P['providers'][n]==row for n,row in oldP['providers'].items()),'all127 inherited records literal')
    check(len(c.P['providers'])==128 and set(c.P['providers'])-set(oldP['providers'])==set(c.RETAINED),'only actual accepted core appended')
    check(c.P['topological_order']==[n for n in plan['contexts'][1]['topological_order'] if n not in c.NAMES],'exact topological128 supplier order')
    check((c.C['fixed_graph_count'],len(c.NAMES),c.C['full_theorem_assertions'],c.C['definition_signatures'],c.C['definition_body_assertions'],c.C['axiom_endpoint_count'])==(129,1,2,1,1,3),'thin-only full2/one predicate/three endpoints')
    check(c.C['fixed_order']==list(c.NAMES) and c.RETAINED[0] not in c.NAMES,'accepted core excluded from target actions')
    t=c.C['targets'][0];repair=json.loads((W/'input/clock_repair/repair.json').read_bytes())
    peer=json.loads((W/'peers/clock_delta/report.json').read_bytes())
    c.exact((W/t['source_path']).read_bytes(),repair['selected'])
    c.exact((W/t['audit_path']).read_bytes(),repair['audit_unchanged'])
    check(peer['exact_changes']==repair['changes'] and peer['reviewer']=='/root' and peer['status']=='PASS_SOURCE_DELTA_NATIVE_PENDING','actual independent repair peer bound')
    check(c.C['historical_boundaries']['inherited127']==oldC['historical_boundaries'],'inherited historical qualifications literal')
    check(c.C['historical_boundaries']['historical_fourth_gate_imputed'] is False and c.C['historical_boundaries']['canonical_adoption_imputed'] is False,'no historical gate or canonical upgrade')
    capture=json.loads((Q/'capture.json').read_bytes())
    check(capture['accepted_modules']==list(c.RETAINED) and capture['unaccepted_modules']==list(c.NAMES)
          and capture['whole_context_completion_exists'] is False and capture['completion_imputed'] is False,'core acceptance retained without whole-context completion')
    check(c.C['retained_acceptances'][c.RETAINED[0]]['completion'] is None and c.C['retained_acceptances'][c.RETAINED[0]]['whole_context_completion'] is False,'no manufactured completion descriptor')
    restoration=json.loads((W/'stage/restoration.json').read_bytes())
    check(restoration['provider_count']==len(restoration['records'])==128 and restoration['new_compilations']==restoration['new_replays']==restoration['native_actions']==0,'128 exact copies without proof actions')
    ready=json.loads((W/'input/runtime_readiness.json').read_bytes())
    check(ready['status']=='EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION' and ready['native_calls']==ready['provider_rebuilds']==ready['provider_replays']==0,'runtime byte inspection only')
except BaseException:
    error=traceback.format_exc()
def rec(p):return dict(relative_path=str(p.relative_to(W)),bytes=p.stat().st_size,sha256=c.sha(p),git_blob=c.git(p.read_bytes()))
files=sorted(p for p in W.rglob('*') if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and not str(p.relative_to(W)).startswith('stage/lib/') and p not in (W/'readiness.json',W/'path_map.json',W/'controls/manifest.json'))
report=dict(schema='p196.boundary.thin-clock.exact128-preflight.v1',status='PASS_READY_ROOT_ONLY_NATIVE' if error is None else 'FAILED_READONLY_PREPARATION',
 passed=sum(x['passed'] for x in checks),failed=sum(not x['passed'] for x in checks),checks=checks,error=error,
 providers=128,graph_count=129,targets=1,full_theorems=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoints=3,new_planned_actions=4,
 native_actions=0,accepted_dependency_compilations=0,accepted_dependency_replays=0,core_provider_recompiled=False,core_provider_replayed=False,
 original_partial_context_completion_imputed=False,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False,checked_files=[rec(p) for p in files])
out=W/'readiness.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ('checks','checked_files')},indent=2))
if error:raise SystemExit(1)
