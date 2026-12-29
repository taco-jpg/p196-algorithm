"""Read-only exact129 readiness inspection; no Lean, checker, or accepted proof execution."""
from pathlib import Path
import ast,importlib.util,json,sys,traceback
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
sys.path.insert(0,str(W/'controls'))
spec=importlib.util.spec_from_file_location('composition_preflight_common',W/'controls/common.py')
c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
checks=[]
def check(ok,message):
    checks.append(dict(check=message,passed=bool(ok)))
    if not ok:raise RuntimeError(message)
c.need=check
error=None
try:
    check(not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists(),'new target scope uninvoked')
    for p in sorted((W/'controls').glob('*.py')):
        ast.parse(p.read_text());check(True,'Python syntax '+p.name)
    for n in ('prepare_recovery.py','preflight.py','seal_controls.py'):
        ast.parse((W/n).read_text());check(True,'Python syntax '+n)
    c.check_inputs()
    delta=json.loads((W/'controls/control_delta.json').read_bytes())
    runner=(W/'controls/run_composition.py').read_text();inverse=runner
    for edit in reversed(delta['runner_changes']):
        check(inverse.count(edit['after'])==1,'unique runner scope edit')
        inverse=inverse.replace(edit['after'],edit['before'],1)
    check(inverse==(W/'reference/runner.original.py').read_text(),'literal whole runner inverse')
    common=(W/'reference/common.original.py').read_text()
    for edit in delta['common_changes']:
        check(common.count(edit['before'])==1,'unique common scope edit')
        common=common.replace(edit['before'],edit['after'],1)
    check(common==(W/'controls/common.py').read_text(),'complete common derivation')
    block=runner[runner.index('    try:\n     text=action'):runner.index('    except BaseException')].encode()
    c.exact(block,delta['complete_four_gate_block'])
    check(delta['complete_four_gate_block_unchanged'] is True,'four original gate bodies unchanged')
    check((W/'controls/baseline120_authority.py').read_bytes()==(W/'reference/baseline_authority.original.py').read_bytes() and delta['baseline_runtime_authority_unchanged'] is True,'complete baseline/runtime authority unchanged')
    check((W/'controls/portable126_authority.py').read_bytes()==(W/'reference/portable126_authority.original.py').read_bytes() and delta['portable126_authority_unchanged'] is True,'complete126 authority unchanged')
    c.exact((W/'controls/portable_authority.py').read_bytes(),dict(bytes=18289,sha256='c34e83093de5248519300502abe29a7a805a25a288fa404331534d21b52779bd',git_blob='35972a84c382408ddf45060dd342ad2126cc2fe8'))
    c.exact((W/'input/accepted129_binding.template.json').read_bytes(),dict(bytes=18647,sha256='0d836b3fa86a35cb6709d4de317285b56ee914c43c8797fe8ff6ca24fd6e66c6',git_blob='249c839b1375a5052f3b9d5955f03dafef586521'))
    check(c.C['historical_boundaries']==dict(original84=84,active_original84=84,additional_historical=42,inherited_scoped_native_providers=3,original_historical_gate_count=3,historical_wall_seconds=1210,new_fourth_historical_gate_imputed=False,canonical_adoption_imputed=False),'historical qualifications preserved')
    check(len(c.P['providers'])==129 and len(c.NAMES)==1 and c.C['fixed_graph_count']==130,'minimal129/130 graph counts')
    packet=json.loads((W/'input/source_packet/packet_map.json').read_bytes())
    plan=json.loads((W/'input/source_packet/dependency_plan.json').read_bytes())
    base=json.loads((W/'input/accepted126.json').read_bytes())
    donors={'P196.Direct196Overflow.BFifteenEightFamilyReturn','P196.Direct196Overflow.BSixteenSevenZero','P196.Direct196Overflow.BSixteenSixteenReturn'}
    check(plan['providers']==c.P['providers'] and plan['topological_order']==c.P['topological_order'],'all129 author provider records and exact order literal')
    check({n:v for n,v in c.P['providers'].items() if n not in donors}==base['providers'],'all126 accepted provider records literal')
    check((plan['provider_count'],plan['p196_graph_nodes'],plan['standard_runtime_roots'])==(129,130,['Lean','Std']),'author graph exact')
    check(plan['graph']==json.loads((W/'input/dependency_graph.json').read_bytes()),'complete source graph exact')
    check((W/'input/source_graph_plan.json').read_bytes()==(W/'input/source_packet/dependency_plan.json').read_bytes(),'complete author graph plan retained verbatim')
    t=c.C['targets'][0]
    check(t['module']==plan['module']==c.NAMES[0] and t['imports']==plan['imports'],'one exact composition target')
    for key in ('source','audit'):
        check({k:t[key][k] for k in ('bytes','sha256','git_blob')}=={k:plan[key][k] for k in ('bytes','sha256','git_blob')},'selected '+key+' literal')
    check((t['full_theorem_assertions'],t['definition_signatures'],t['definition_body_assertions'],len(t['endpoints']))==(2,2,2,4),'full2/two predicate/four prints exact')
    check(set(c.C['retained_acceptances'])==donors,'only three actual accepted return modules added as scoped suppliers')
    check(packet['status']=='SOURCE_ONLY_UNCOMPILED' and len(packet['payloads'])==33,'complete original author packet preserved')
    binding=json.loads((W/'input/accepted129_binding.json').read_bytes())
    template=json.loads((W/'input/accepted129_binding.template.json').read_bytes())
    fill=[]
    for n,original in template['suppliers'].items():
        for i,action in enumerate(original['actions']):
            for kind in ('record','log'):
                current=binding['suppliers'][n]['actions'][i][kind]
                for k in ('bytes','sha256','git_blob'):
                    if action[kind][k] is None:
                        check(current[k] is not None,'original action/log pin completed')
                        fill.append((n,i,kind,k,current[k]));current[k]=None
    check(binding==template,'only null original action/log pins filled')
    check(len(fill)>0,'binding completion records actual copied files')
    check(all(delta[k]==0 for k in ('provider_record_changes','accepted_dependency_rebuilds','accepted_dependency_replays','native_actions')),'no provider edit or proof execution')
except BaseException:
    error=traceback.format_exc()
def rec(p):return dict(relative_path=str(p.relative_to(W)),bytes=p.stat().st_size,sha256=c.sha(p),git_blob=c.git(p.read_bytes()))
frozen_files=sorted(p for p in W.rglob('*') if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and not str(p.relative_to(W)).startswith('stage/lib/') and p not in (W/'readiness.json',W/'path_map.json',W/'controls/manifest.json'))
report=dict(schema='p196.fifteen-eight-sixteen-sixteen-preflight.v1',
 status='PASS_READY_ROOT_ONLY_NATIVE' if error is None else 'FAILED_READONLY_PREPARATION',
 passed=sum(x['passed'] for x in checks),failed=sum(not x['passed'] for x in checks),
 checks=checks,error=error,providers=129,graph_count=130,full_theorems=2,definition_signatures=2,
 definition_body_assertions=2,axiom_endpoints=4,new_planned_actions=4,native_actions=0,
 accepted_dependency_compilations=0,accepted_dependency_replays=0,historical_fourth_gate_imputed=False,
 canonical_adoption_imputed=False,checked_files=[rec(p) for p in frozen_files])
out=W/'readiness.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ('checks','checked_files')},indent=2))
if error:raise SystemExit(1)
