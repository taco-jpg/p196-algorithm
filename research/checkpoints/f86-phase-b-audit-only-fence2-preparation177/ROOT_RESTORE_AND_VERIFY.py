from pathlib import Path
import ast, hashlib, json, os, stat, time

work = Path('/workspace/scratch/root468-phase-b-audit177')
root = Path('/workspace/scratch/cap-phase-b-direct-audit-continuation176')
bodies = json.loads((work / 'CACHED_PREPARATION.json').read_text())
started = time.monotonic()

def pin(path):
    path = Path(path)
    data = path.read_bytes()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
            'mode': '100644'}

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + '\n')

def frozen_write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    data = text.encode()
    if path.exists():
        assert path.read_bytes() == data, str(path)
    else:
        path.write_bytes(data)

assert not (root / 'ACTIVATION_CONSUMED.json').exists()
assert not (root / 'LEAN_VERIFICATION.json').exists()
for name, text in bodies.items():
    assert '..' not in Path(name).parts and not Path(name).is_absolute()
    frozen_write(work / 'baseline_packet' / name, text)
    if name not in ['verify_literal_audit_only.py', 'PRELAUNCH_AUTHORITY.json', 'RESTORATION_READBACK.json']:
        frozen_write(root / name, text)

original = bodies['verify_literal_audit_only.py']
assert original.count("['fence']==1") == 2
runner = original.replace("['fence']==1", "['fence']==2")
assert runner.replace("['fence']==2", "['fence']==1") == original
frozen_write(root / 'verify_literal_audit_only.py', runner)
current_ast = ast.parse(runner)
prior_ast = ast.parse(bodies['reference/PRIOR_RUNNER.py'])
def function(tree, name):
    return next(x for x in ast.walk(tree) if isinstance(x, ast.FunctionDef) and x.name == name)
for name in ['pin', 'stamp', 'save', 'check_generated', 'axiom_reports', 'setup']:
    assert ast.dump(function(current_ast, name), include_attributes=False) == ast.dump(function(prior_ast, name), include_attributes=False), name
popen = [x for x in ast.walk(current_ast) if isinstance(x, ast.Call) and isinstance(x.func, ast.Attribute) and isinstance(x.func.value, ast.Name) and x.func.value.id == 'subprocess' and x.func.attr == 'Popen']
assert len(popen) == 1
stages = next(x.value for x in current_ast.body if isinstance(x, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'stages' for t in x.targets))
assert isinstance(stages, ast.List) and len(stages.elts) == 1
assert isinstance(stages.elts[0], ast.Tuple) and stages.elts[0].elts[2].value == 'literal_audit'

inputs = json.loads((root / 'INPUT_BINDINGS.json').read_text())
assert len(inputs['objects']) == 99 and len(inputs['runtime_and_standard']) == 1476
assert inputs['sources']['audit']['path'] == str(root / 'source/EightSeventeenExitPortsAudit.lean')
(root / 'source/EightSeventeenExitPortsAudit.lean').chmod(inputs['sources']['audit']['permissions'])
for item in inputs['objects']:
    path = Path(item['path'])
    assert stat.S_ISREG(path.lstat().st_mode) and pin(path) == item['binding'], str(path)
    assert stat.S_IMODE(path.stat().st_mode) == item['permissions'], str(path)
for item in inputs['runtime_and_standard']:
    path = Path(item['path'])
    assert pin(path) == {k: item[k] for k in ['bytes', 'sha256', 'git_blob_sha1', 'mode']}, str(path)
    assert stat.S_IMODE(path.stat().st_mode) == item['permissions'], str(path)
for item in inputs['sources'].values():
    path = Path(item['path'])
    assert stat.S_ISREG(path.lstat().st_mode) and pin(path) == item['binding'], str(path)
    assert stat.S_IMODE(path.stat().st_mode) == item['permissions'], str(path)
for item in inputs['saved_stage_evidence']:
    path = Path(item['path'])
    assert stat.S_ISREG(path.lstat().st_mode) and pin(path) == item['binding'], str(path)
old_report = Path('/workspace/scratch/root468-phase-b-native175/LEAN_VERIFICATION.json')
assert old_report.read_bytes() == (root / 'reference/FAILED_LEAN_VERIFICATION.json').read_bytes()
assert pin(old_report) == inputs['saved_report_binding']
reused = inputs['reused_compiled_object']
obj = Path(reused['path'])
assert stat.S_ISREG(obj.lstat().st_mode) and pin(obj) == reused['binding']
assert reused['binding']['bytes'] == 2037368
assert reused['binding']['sha256'] == 'd54b178cf5aefd428eae9ecbf6cf56c5ef5f78f8bd8d07b3610a3a2c97083d5d'
restoration = {'schema': 1, 'status': 'PASS_ROOT_PHYSICAL_RESTORATION',
    'physical_check_performed': True, 'input_bindings': pin(root / 'INPUT_BINDINGS.json'),
    'reused_object': pin(obj), 'reused_object_permissions': stat.S_IMODE(obj.stat().st_mode),
    'object_whole_body_verified': True, 'all_saved_stage_files_verified': True,
    'all_99_inputs_and_1476_runtime_and_2_sources_verified': True,
    'saved_stage_files': inputs['saved_stage_evidence'], 'original_failed_report_exact': True,
    'source_compile_repeated': False, 'official_replay_repeated': False, 'native_processes': 0}
save(root / 'RESTORATION_READBACK.json', restoration)
claim = json.loads((work / 'CURRENT_CLAIM.json').read_text())['task']
assert claim['agentNumber'] == 468 and claim['owner'] == 'bowen' and claim['fence'] == 2
assert claim['taskId'] == 'p196-f86-eight-seventeen-phase-b-exit-native'
authority = json.loads(bodies['PRELAUNCH_AUTHORITY.json'])
authority.update(fence=2, task=claim, status='DISABLED_CURRENT_FENCE2_PHYSICAL_RESTORATION_COMPLETE', restoration_readback=pin(root / 'RESTORATION_READBACK.json'))
assert authority['native_enabled'] is False and authority['root_review_complete'] is False
save(root / 'PRELAUNCH_AUTHORITY.json', authority)
review = {'schema': 1, 'status': 'PASS_ROOT_CURRENT_AUDIT_ONLY_CONTROL_REVIEW',
    'source_preparation': 'd5e992693e8d6f4a668743cae2a8f2ef853539d8',
    'original_runner_inverse_groups': 13, 'fence_only_occurrences': 2,
    'python_ast': True, 'unchanged_functions': ['pin', 'stamp', 'save', 'check_generated', 'axiom_reports', 'setup'],
    'popen_sites': 1, 'planned_stages': ['literal_audit'], 'physical_inputs': 99,
    'physical_runtime_and_standard': 1476, 'physical_sources': 2, 'saved_stage_files': 6,
    'existing_object_whole_exact': True, 'old_report_whole_exact': True,
    'runner': pin(root / 'verify_literal_audit_only.py'), 'inputs': pin(root / 'INPUT_BINDINGS.json'),
    'restoration': pin(root / 'RESTORATION_READBACK.json'), 'prior_seconds': '184.989905597',
    'cpu_available': 1 in os.sched_getaffinity(0), 'data_elapsed_seconds': time.monotonic() - started,
    'native_processes': 0, 'P196': 'UNDECIDED'}
assert review['cpu_available']
save(work / 'ROOT_CURRENT_CONTROL_REVIEW.json', review)
print(json.dumps({k: review[k] for k in ['status', 'physical_inputs', 'physical_runtime_and_standard', 'planned_stages', 'data_elapsed_seconds', 'native_processes']}))
