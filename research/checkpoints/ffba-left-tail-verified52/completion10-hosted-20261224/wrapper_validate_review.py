"""Independent static wrapper review; proof, intake, and subprocess calls are prohibited."""
import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import zipfile
import yaml

sys.dont_write_bytecode = True
OUT = Path(__file__).resolve().parent
ROOT = Path('/dev/shm/p196_ffba_completion10_preparation_root/checkout')
PREFIX = 'research/checkpoints/ffba-left-tail-verified52/'
PACKET = ROOT/PREFIX/'completion10-hosted-20261224'
INTAKE = ROOT/PREFIX/'accepted278-intake-controls-20261224'
SOURCES = ROOT/PREFIX/'completion10-source-20261224'
sha = lambda raw:hashlib.sha256(raw).hexdigest()
def frozen(path, expected):
    raw = path.read_bytes()
    assert sha(raw) == expected, str(path)
    return raw
def forbidden(*args, **kwargs):
    raise AssertionError('Proof/intake/subprocess execution prohibited in static review')
for name in ['Popen','run','call','check_call','check_output']:
    setattr(subprocess,name,forbidden)

controller = frozen(PACKET/'completion10_runner.py',
    '083da66e278e808c3bc3f73755a490408441f330a51f18ed33eeef2f2bccdad7')
workflow = frozen(ROOT/'.github/workflows/ffba-completion10.yml',
    '77e691e236b5a9ac3effdd839cfff396354d7889cb7b38a59f7fb60d2fd1d398')
control = json.loads(frozen(PACKET/'control_manifest.json',
    '5d88f595f970f857ba45c74475682c27ad4a8d9ac91b00d149216c3d47148acd'))
assert len(control['files']) == len({r['path'] for r in control['files']}) == 123
for row in control['files']:
    raw = frozen(ROOT/row['path'],row['sha256'])
    assert len(raw) == row['bytes']
    if row['path'].endswith('.py'): ast.parse(raw)

with zipfile.ZipFile('/dev/shm/p196_ffba278_recovery/P196_Completion12_Accepted8_51655579941.zip') as z:
    baseline = z.read('original_artifact/published_controls/completion12_runner.py')
    baseline_workflow = z.read('original_artifact/published_controls/workflow.yml.txt')
assert sha(baseline) == '68c22550ba00e65a472293168ee300d1fb53ba6e0ec3b4801b534c5f208ba474'
old_functions = {n.name:ast.dump(n,include_attributes=False) for n in ast.parse(baseline).body if isinstance(n,ast.FunctionDef)}
new_functions = {n.name:ast.dump(n,include_attributes=False) for n in ast.parse(controller).body if isinstance(n,ast.FunctionDef)}
assert set(old_functions) == set(new_functions)
assert new_functions['gate_targets'] == old_functions['gate_targets']
assert new_functions['read_plan'] == old_functions['read_plan']
assert sha(new_functions['gate_targets'].encode()) == '2dbc7c1083e04bc9996f0bbad5a121da057b92dc6704bdcaa6b1c2839895286b'

spec = importlib.util.spec_from_file_location('p196_completion10_independent_review',PACKET/'completion10_runner.py')
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
module.intake_adapter.prepare = forbidden
module.intake_adapter.read_intake = forbidden
module.prepare = forbidden
module.read_plan = forbidden
module.gate_targets = forbidden
source_review, intake_review = module.reviews()
target = json.loads((SOURCES/'manifest.json').read_bytes())
registry = json.loads((SOURCES/'registry.json').read_bytes())
core = json.loads((INTAKE/'accepted278_core.json').read_bytes())
rows = module.target_rows(target,registry,core['pairs'])
assert len(rows) == 10 and sum(len(r['endpoints']) for r in rows) == 17
assert target['accepted_context']['completion12']['whole_original_gate_passed'] is False
assert target['accepted_context']['completion12']['individual_passes'] == 8
assert len(target['accepted_context']['completion12']['failed_modules']) == 3
assert len(target['accepted_context']['completion12']['blocked_modules']) == 1
assert len(target['accepted_direct_dependencies']) == 9
assert {r['module'] for r in rows}.isdisjoint({r['module'] for r in core['pairs']})
assert module.PRIOR_GATE_SHA == module.intake_adapter.GATE_SHA == '7a31ff2eccb79ddebcc73e748e33d97f1e2433275cebd479b4997ebbc8ebf32d'
assert module.LIMITS == {'address_space_bytes':8589934592,'cpu_seconds':1200,'lean_threads':1,'wall_seconds':1200}
assert module.intake_adapter.PARSER_RELATIVE == 'prior270/prior255/lean_source.py'
assert module.intake_adapter.ARTIFACT_ID == 17797076364
assert module.intake_adapter.ARTIFACT_SHA == '9d43a496e471ee9a240041f3de2cad7d26856b31b002782e00ce4c28e66e049b'
parser = module.load_python(INTAKE/module.intake_adapter.PARSER_RELATIVE,module.PARSER_SHA,'p196_completion10_source_parser_review')
for row in rows:
    raw = frozen(SOURCES/row['source_path'],row['source_sha256'])
    assert len(raw) == row['source_utf8_bytes']
    module.validate_imports(parser,raw,row['imports'],new=True)

binding = json.loads((PACKET/'source_tree_binding.json').read_bytes())
assert binding['status'] == 'ALL64_EXACT_REMOTE_READBACKS_PASS'
assert source_review['status'] == 'PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING'
assert len(binding['actual_tree_file_readbacks']) == 64
for row in binding['actual_tree_file_readbacks']:
    raw = frozen(ROOT/row['path'],row['source_sha256'])
    assert len(raw) == row['utf8_bytes'] and row['exact'] is True
assert sum(r['utf8_bytes'] for r in binding['actual_tree_file_readbacks']) == 455991
source_paths = {r['path'] for r in binding['actual_tree_file_readbacks']}
assert source_paths == {r['path'] for r in control['files'] if r['path'].startswith(PREFIX+'completion10-source-20261224/')}
intake_files = [r for r in control['files'] if r['path'].startswith(PREFIX+'accepted278-intake-controls-20261224/')]
assert len(intake_files) == 54

doc = yaml.safe_load(workflow)
old_doc = yaml.safe_load(baseline_workflow)
assert doc['on'] == {'push':{'branches':['research/ffba-completion10-20261224']}}
assert doc['permissions'] == {'contents':'read','actions':'read'}
assert doc['concurrency']['cancel-in-progress'] is False
job = doc['jobs']['reuse-and-check']; old_job = old_doc['jobs']['reuse-and-check']
assert job['timeout-minutes'] == old_job['timeout-minutes'] == 360
assert job['env']['LEAN_NUM_THREADS'] == job['env']['KERNEL_REPLAY_JOBS'] == job['env']['KERNEL_REPLAY_BATCH_SIZE'] == '1'
steps = job['steps']
assert steps[0]['uses'] == 'actions/checkout@v4' and steps[0]['with']['persist-credentials'] is False
prefixes = steps[0]['with']['sparse-checkout'].split()
assert all(any(r['path']==p or r['path'].startswith(p+'/') for p in prefixes) for r in control['files'])
python_blocks = []
for step in steps:
    text = step.get('run','')
    if "python3 - <<'PY'" in text:
        body = text.split("python3 - <<'PY'\n",1)[1].rsplit('\nPY',1)[0]
        ast.parse(body); python_blocks.append(body)
assert len(python_blocks) == 5
assert '"id":17797076364' in python_blocks[1]
assert 'coupling-artifact' not in workflow.decode()
assert steps[3]['run'] == old_job['steps'][3]['run']
assert steps[4]['timeout-minutes'] == old_job['steps'][4]['timeout-minutes'] == 20
assert steps[6]['timeout-minutes'] == old_job['steps'][6]['timeout-minutes'] == 330
assert steps[-2]['if'] == steps[-1]['if'] == 'always()'
assert steps[-1]['uses'] == 'actions/upload-artifact@v4'
assert steps[-1]['with']['if-no-files-found'] == 'error' and steps[-1]['with']['retention-days'] == 90
assert 'BEGIN_FULL_RECEIPT ' in steps[-2]['run'] and 'END_FULL_RECEIPT ' in steps[-2]['run']
assert 'FAILED_AND_BLOCKED_NOT_ACCEPTED' in steps[-2]['run']

report = {'schema':'p196-completion10-independent-static-validation/v1',
    'status':'PASS_STATIC_SOURCE_CONTROL_AND_INTERFACE_ONLY',
    'controller_sha256':sha(controller),'workflow_sha256':sha(workflow),
    'control_manifest_sha256':sha((PACKET/'control_manifest.json').read_bytes()),
    'actual_checkout_inputs_verified':123,'source_tree_files_verified':64,'unchanged_intake_files_verified':54,
    'accepted_pairs':278,'new_modules':10,'new_endpoint_audits':17,'accepted_direct_dependencies':9,
    'baseline_controller_sha256':sha(baseline),
    'gate_targets_ast_sha256':sha(new_functions['gate_targets'].encode()),
    'unchanged_functions':['gate_targets','read_plan'],
    'changed_functions':[n for n in new_functions if new_functions[n]!=old_functions[n]],
    'actual_source_review_status_preserved':True,'original_tree_binding_status_preserved':True,
    'single_original_artifact':17797076364,'python_workflow_blocks_parsed':5,
    'permissions':doc['permissions'],'job_minutes':360,'proof_step_minutes':330,'per_process_limits':module.LIMITS,
    'subprocess_calls_blocked':True,'prepare_calls':0,'read_intake_calls':0,'proof_calls':0,'queries':0,
    'artifact_downloads':0,'ref_updates':0,'workflow_activations':0,'p196_decided':False}
(OUT/'validation.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps(report,indent=2))
