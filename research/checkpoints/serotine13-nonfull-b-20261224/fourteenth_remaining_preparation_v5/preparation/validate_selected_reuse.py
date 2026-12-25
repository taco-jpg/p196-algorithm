"""Exercise exact new input identities and unchanged audit/stage validators, no native."""
from pathlib import Path
from types import SimpleNamespace
import ast, hashlib, importlib.util, json, sys, zipfile

R = Path('/workspace/scratch/4b38b451f007')
BASE = R / 'nonfull_b_fourteenth_remaining_v5'
GATE, CI = BASE / 'gate', BASE / 'ci'
ACTUAL = R / 'nonfull_b_fourteenth_control_run51696656971'
FROZEN = ACTUAL / 'evidence/frozen_packet'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
def methods(source):
    return {n.name: ast.dump(n, include_attributes=False) for n in ast.walk(ast.parse(source))
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}
original = (FROZEN / 'runner.py').read_text()
current = (GATE / 'runner.py').read_text()
old_methods, new_methods = methods(original), methods(current)
unchanged = ['run_native','parse_axioms','artifact_path','dedup','check_prior_restoration_failure',
             'restore_accepted_phase','utc_now','imports','source_file','save','main']
for name in unchanged:
    assert old_methods[name] == new_methods[name], name
def target_loop(source):
    tree = ast.parse(source)
    node = next(n for n in ast.walk(tree) if isinstance(n,ast.FunctionDef) and n.name=='verify_candidates')
    return next(n for n in node.body if isinstance(n,ast.For))
assert ast.dump(target_loop(original),include_attributes=False) == ast.dump(target_loop(current),include_attributes=False)
for name in ['accepted_objects.py','runtime_reuse.py','accepted_phase.py']:
    assert (GATE/name).read_bytes() == (FROZEN/name).read_bytes(), name
for name in ['restore_accepted_fourteenth_prefixes','check_fourteenth_passed_stage']:
    assert methods((GATE/'accepted_fourteenth_prefixes.py').read_text())[name] == methods((FROZEN/'accepted_fourteenth_prefixes.py').read_text())[name]
research = (GATE/'accepted_research.py').read_text()
expected = (FROZEN/'accepted_research.py').read_text().replace(
    "== 68, 'exact68 accepted research objects'", "== 75, 'exact75 accepted research objects'").replace(
    "['prior_compilations_reused'] = 68", "['prior_compilations_reused'] = 75")
assert research == expected
sys.dont_write_bytecode = True
sys.path.insert(0,str(GATE))
spec = importlib.util.spec_from_file_location('p196_remaining_v5_identity', GATE/'runner.py')
module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
args = SimpleNamespace(pins=str(GATE/'pins.json'),work=str(CI/'selected_identity_work'),
    output=str(CI/'selected_identity_evidence'),identity_only=True,local_inputs=None)
gate = module.Gate(args)
def blocked(*args,**kwargs):
    raise AssertionError('native and network operations are forbidden in selected input identity review')
gate.run_native = gate.api = gate.download = blocked
gate.preflight()
p = gate.p
pin = p['accepted_research_artifacts']['accepted_fourteenth_completed']
archive = ACTUAL/'artifact17813333648.zip'
assert sha(archive.read_bytes()) == pin['zip_sha256']
selected = [row for row in p['accepted_research_modules'] if row['artifact_label']=='accepted_fourteenth_completed']
assert len(selected) == 7
results = []
with zipfile.ZipFile(archive) as z:
    receipt_raw, pins_raw = z.read('receipt.json'), z.read('pins.json')
    assert sha(receipt_raw) == pin['receipt_sha256'] and sha(pins_raw) == pin['pins_sha256']
    report, old = json.loads(receipt_raw), json.loads(pins_raw)
    assert report['status'] == 'FAILED' and report['native_processes_started'] == 25
    gate.check_original_dependency_provenance('accepted_fourteenth_completed',pin,old)
    for row in selected:
        index = next(i for i,r in enumerate(old['modules']) if r['module']==row['module'])
        target = old['modules'][index]
        state = next(r for r in report['modules'] if r['module']==row['module'])
        source = z.read(row['source_file_in_artifact']); obj = z.read(row['object_file_in_artifact'])
        audit = z.read('frozen_packet/'+target['audit_file'])
        assert source == gate.source_file(row['source_file']).read_bytes()
        assert len(source)==row['source_bytes'] and sha(source)==row['source_sha256']==state['source_sha256']
        assert len(obj)==row['object_bytes'] and all(sha(obj)==state[key]==row['object_sha256'] for key in
            ['object_sha256_before_replay','object_sha256_after_replay','object_sha256_after_audit'])
        assert state['same_object'] and state['status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
        gate.check_original_full_type_audit(row,target,audit)
        stage_records=[]
        for phase in ['compile','replay','imported_audit']:
            label=str(index).zfill(2)+'_'+row['module']+'_'+phase
            step=next(s for s in report['steps'] if s['label']==label)
            log=z.read('logs/'+label+'.log')
            gate.check_fourteenth_passed_stage(step,phase,row['module'],log)
            if phase=='imported_audit':
                findings=gate.parse_axioms_text(log.decode())
                assert findings==state['axioms'] and set(findings)==set(row['audited_endpoints'])
                assert all(set(values)<=set(p['allowed_axioms']) for values in findings.values())
            stage_records.append({'label':label,'log_sha256':sha(log),'original_exit':step['exit']})
        results.append(dict(module=row['module'],source_sha256=sha(source),object_sha256=sha(obj),
            audit_sha256=sha(audit),original_run_id=pin['run_id'],original_stages=stage_records))
out=dict(status='SELECTED_SEVEN_GENUINE_INPUT_IDENTITIES_PASSED_NO_NATIVE',
    source_preflight_passed=True, original_aggregate_status='FAILED',
    exact_current_scope=[10,21], exact_accepted_closure=[93,75,7,1,3],
    unchanged_runner_functions=unchanged, unchanged_per_target_native_loop=True,
    accepted_research_change='exact two count literals and their matching diagnostic only',
    selected_inputs=results, original_accepted_but_unneeded='P196Research13.BFourteenthNongrowthPrefixControl',
    actual_generic_restoration_loop_executed=False, object_files_materialized=0,
    old_accepted_object_materializations=0, native_processes=0, network_requests=0,
    runner_sha256=sha((GATE/'runner.py').read_bytes()),
    pins_sha256=sha((GATE/'pins.json').read_bytes()), script_sha256=sha(Path(__file__).read_bytes()))
dest=CI/'selected_reuse_validation.json'
dest.write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':out['status'],'selected_modules':7,'original_stages_checked':21,
    'sha256':sha(dest.read_bytes()),'native_processes':0,'object_materializations':0}))
