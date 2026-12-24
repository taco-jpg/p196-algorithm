"""Independent data-only review; no intake, subprocess, or proof execution."""
import ast
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import yaml

sys.dont_write_bytecode = True
WORK = Path('/workspace/scratch/ffba608bf883')
OUT = Path(__file__).resolve().parent
CHECKOUT = WORK/'remote_validation/completion12_preparation/checkout'
PREFIX = 'research/checkpoints/ffba-left-tail-verified52'
PACKET = CHECKOUT/PREFIX/'completion12-hosted-20261224'
SOURCE = CHECKOUT/PREFIX/'completion12-source-20261224'
INTAKE = CHECKOUT/PREFIX/'accepted270-intake-controls-20261224'
OLD = WORK/'remote_validation/coupling3_preparation/checkout'/PREFIX/'coupling3-hosted-20261224/coupling3_runner.py'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
control_raw = (PACKET/'control_manifest.json').read_bytes()
assert sha(control_raw) == 'af7f929126686f902058884b7f978fce198bea4a33d41642a85629db8a9b1129'
control = json.loads(control_raw)
assert (control['accepted_pairs'],control['new_modules'],control['new_endpoint_audits']) == (270,12,24)
assert len(control['files']) == len({r['path'] for r in control['files']}) == 96
assert control['accepted_source_compilations'] == control['accepted_object_replays'] == control['new_queries'] == 0
assert control['p196_decided'] is False
python_files = []
for row in control['files']:
    path = CHECKOUT/row['path']
    assert path.resolve().is_relative_to(CHECKOUT.resolve())
    raw = path.read_bytes()
    assert sha(raw) == row['sha256'] and len(raw) == row['bytes'], row['path']
    if path.suffix == '.py':
        ast.parse(raw)
        python_files.append(row['path'])

binding = json.loads((PACKET/'source_tree_binding.json').read_bytes())
assert sha((PACKET/'source_tree_binding.json').read_bytes()) == '3bb5304c0d9d9ecb4d2e671e66296da3654579be3bdb2ac1a1be5aeac8968340'
assert binding['status'] == 'PASS_IMMUTABLE_TREE_BINDING_SOURCE_ONLY'
source_review = json.loads((PACKET/'source_interface_review.json').read_bytes())
assert source_review['status'] == 'PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING'
source_input_paths = {r['path'] for r in control['files'] if '/completion12-source-20261224/' in r['path']}
assert source_input_paths == {PREFIX+'/completion12-source-20261224/'+r['path'] for r in binding['files']}
assert len(source_input_paths) == 49
for row in binding['files']:
    raw = (SOURCE/row['path']).read_bytes()
    assert sha(raw) == row['sha256'] and len(raw) == row['bytes'] and row['exact'] is True
intake_input_paths = {r['path'] for r in control['files'] if '/accepted270-intake-controls-20261224/' in r['path']}
assert len(intake_input_paths) == 42

workflow = (CHECKOUT/'.github/workflows/ffba-completion12.yml').read_text()
assert sha(workflow.encode()) == '792d873c26e790eb60bfd123aad1dbea55ebdfbfd8bfb69ebc8eea8b6bdb3e9c'
flow = yaml.safe_load(workflow)
assert flow['on'] == {'push':{'branches':['research/ffba-completion12-20261224']}}
assert flow['permissions'] == {'contents':'read','actions':'read'}
assert flow['concurrency']['cancel-in-progress'] is False
job = flow['jobs']['reuse-and-check']
assert job['timeout-minutes'] == 360
assert all(job['env'][n] == '1' for n in ['LEAN_NUM_THREADS','KERNEL_REPLAY_JOBS','KERNEL_REPLAY_BATCH_SIZE'])
steps = job['steps']
checkout = steps[0]
assert checkout['with']['persist-credentials'] is False
sparse = checkout['with']['sparse-checkout'].splitlines()
extra_paths = [PREFIX+'/completion12-hosted-20261224/'+n for n in ['control_manifest.json','static_validation.json']]+['.github/workflows/ffba-completion12.yml']
all_paths = [r['path'] for r in control['files']]+extra_paths
assert len(set(all_paths)) == 99
assert all(any(p == s or p.startswith(s+'/') for s in sparse) for p in all_paths)
blocks = []
for step in steps:
    run = step.get('run','')
    if "python3 - <<'PY'\n" in run:
        code = run.split("python3 - <<'PY'\n",1)[1].split('\nPY',1)[0]
        ast.parse(code)
        blocks.append(code)
assert len(blocks) == 5
assert next(s for s in steps if s.get('name','').startswith('Verify12'))['timeout-minutes'] == 330
assert steps[-1]['if'] == steps[-2]['if'] == 'always()'
assert steps[-1]['with']['retention-days'] == 90 and steps[-1]['with']['compression-level'] == 0
assert 'ulimit -v 8388608' in workflow and 'ulimit -t 1200' in workflow
assert 'e11f65c651edd58d68ba260015d2bfde5102cd7f' in workflow and 'leanprover/lean4:v4.19.0' in workflow
assert all(x in workflow for x in ['17793178484','5edefd8a41d0f6b20dfa53614a43c4774304f3bf2983fff4606d59faa8e91e70','17795185617','e77a75edb6be91df145679017af783c6057b13a816c347a63f832075032993ee'])

controller = PACKET/'completion12_runner.py'
assert sha(controller.read_bytes()) == '68c22550ba00e65a472293168ee300d1fb53ba6e0ec3b4801b534c5f208ba474'
def functions(path):
    return {n.name: ast.dump(n,include_attributes=False) for n in ast.parse(path.read_bytes()).body if isinstance(n,ast.FunctionDef)}
old,new = functions(OLD),functions(controller)
assert old.keys() == new.keys()
assert old['gate_targets'] == new['gate_targets']
changed = [k for k in new if new[k] != old[k]]
assert set(changed) == {'load_intake','reviews','target_rows','plan_binding','prepare','read_plan','main'}

attempts = []
def blocked(*a,**k):
    attempts.append('forbidden execution')
    raise AssertionError('No subprocess, intake, or proof execution allowed in static review')
for name in ['run','Popen','check_output','call','check_call','getoutput','getstatusoutput']:
    setattr(subprocess,name,blocked)
os.system = blocked
for name in ['posix_spawn','posix_spawnp','spawnl','spawnlp','spawnv','spawnvp']:
    if hasattr(os,name): setattr(os,name,blocked)
spec = importlib.util.spec_from_file_location('independent_completion12_static_review',controller)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
mod.prepare = mod.read_plan = mod.gate_targets = blocked
mod.intake_adapter.prepare = mod.intake_adapter.read_intake = blocked
mod.reviews()
target = json.loads((SOURCE/'manifest.json').read_bytes())
registry = json.loads((SOURCE/'registry.json').read_bytes())
accepted = json.loads((INTAKE/'accepted270_core.json').read_bytes())['pairs']
rows = mod.target_rows(target,registry,accepted)
assert len(rows) == 12 and sum(len(r['endpoints']) for r in rows) == 24
assert len(target['accepted_direct_dependencies']) == 13
parser = mod.load_python(INTAKE/'prior255/lean_source.py',mod.PARSER_SHA,'review_only_lean_parser')
for row in rows:
    raw = (SOURCE/row['source_path']).read_bytes()
    assert sha(raw) == row['source_sha256'] and len(raw) == row['source_utf8_bytes']
    mod.validate_imports(parser,raw,row['imports'],new=True)

negative_checks = []
def reject(label,change):
    t,r,a = copy.deepcopy(target),copy.deepcopy(registry),copy.deepcopy(accepted)
    change(t,r,a)
    try: mod.target_rows(t,r,a)
    except (ValueError,AssertionError,KeyError): negative_checks.append(label)
    else: raise AssertionError('Invalid metadata accepted: '+label)
reject('prior_whole_gate_not_promoted',lambda t,r,a:t['accepted_context'].__setitem__('whole_prior_gates_passed',True))
reject('accepted_proof_calls_not_enabled',lambda t,r,a:t['scope'].__setitem__('accepted_checker_calls',1))
reject('source_pin_change_rejected',lambda t,r,a:t['targets'][0].__setitem__('source_sha256','0'*64))
reject('accepted_dependency_pin_change_rejected',lambda t,r,a:t['accepted_direct_dependencies'][0].__setitem__('object_sha256','0'*64))
reject('duplicate_accepted_name_rejected',lambda t,r,a:a.__setitem__(1,copy.deepcopy(a[0])))
reject('registry_endpoint_change_rejected',lambda t,r,a:r['Completion12']['endpoints'].__setitem__(0,'Unreviewed.endpoint'))
reject('new_target_cannot_select_accepted_module',lambda t,r,a:t['targets'][0].__setitem__('module',a[0]['module']))
original_pinned = mod.pinned
for key,value in [('status','SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING'),('tree','0'*40)]:
    altered = copy.deepcopy(binding)
    altered[key] = value
    def patched(path,expected,altered=altered):
        raw = original_pinned(path,expected)
        return json.dumps(altered).encode() if Path(path).name == 'source_tree_binding.json' else raw
    mod.pinned = patched
    try: mod.reviews()
    except (ValueError,AssertionError,KeyError): negative_checks.append('separate_tree_binding_'+key+'_required')
    else: raise AssertionError('Invalid source tree binding accepted')
mod.pinned = original_pinned
assert attempts == []
result = {
 'schema':'p196-completion12-independent-static-validation/v1',
 'status':'PASS_DATA_ONLY_NO_INTAKE_OR_PROOF',
 'manifest_inputs':96,'total_review_files':99,'source_files':49,'intake_files':42,
 'python_inputs_parsed':len(python_files),'workflow_python_blocks':len(blocks),
 'accepted_pairs':270,'new_modules':12,'new_endpoint_audits':24,'direct_dependencies':13,
 'changed_functions':changed,'gate_targets_ast_identical':True,
 'all_inputs_sparse_checkout_covered':True,'frozen_source_review_status_preserved':True,
 'separate_immutable_tree_binding_required':True,'metadata_rejection_checks':negative_checks,
 'subprocess_calls':0,'prepare_calls':0,'read_intake_calls':0,'proof_calls':0,'downloads':0,
 'p196_decided':False
}
(OUT/'validation.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
