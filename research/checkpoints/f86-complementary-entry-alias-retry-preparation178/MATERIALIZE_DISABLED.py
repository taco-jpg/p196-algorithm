from pathlib import Path
import ast, hashlib, json, os

control = Path(__file__).resolve().parent
data = json.loads((control / 'RETRY_INPUT.json').read_text())
old = Path(data['old_root'])
root = Path(data['new_root'])

def pin(path):
    path = Path(path)
    size = path.stat().st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b'blob ' + str(size).encode() + b'\0')
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1048576), b''):
            sha.update(block)
            git.update(block)
    return dict(bytes=size, sha256=sha.hexdigest(), git_blob_sha1=git.hexdigest(), mode='100644')

def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')

assert pin(old / 'verify_three_stages.py') == data['old_runner_binding']
assert pin(old / 'INPUT_BINDINGS.json') == data['old_bindings_binding']
assert pin(old / 'PRIOR_ATTEMPT_HISTORY.json') == data['old_history_binding']
before_runner = (old / 'verify_three_stages.py').read_text()
inverse = data['runner']
for before, after in reversed(data['runner_changes']):
    assert inverse.count(after) == 1
    inverse = inverse.replace(after, before)
assert inverse == before_runner
ast.parse(data['runner'])
report = json.loads((old / 'LEAN_VERIFICATION.json').read_text())
assert report['status'] == 'FAILED' and len(report['stages']) == 1
assert report['stages'][0]['returncode'] == 1 and not report['stages'][0]['timed_out']
assert report['stages'][0]['object'] is None and not report['generated_objects']
assert report['current_charge_seconds'] == report['all_component_seconds'] == '16.360649335'
assert not root.exists(), 'Fresh isolated retry directory is required'
root.mkdir()
(root / 'source').mkdir()
(root / 'objects').mkdir()
(root / 'reference').mkdir()
inputs = json.loads((old / 'INPUT_BINDINGS.json').read_text())
old_inputs = json.loads((old / 'INPUT_BINDINGS.json').read_text())
assert len(inputs['objects']) == 70 and len(inputs['runtime_and_standard']) == 1476
for item in inputs['objects']:
    original = Path(item['path'])
    relative = original.relative_to(old / 'objects')
    assert pin(original) == item['binding']
    assert original.stat().st_mode & 0o777 == item['permissions']
    target = root / 'objects' / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    os.link(original, target)
    item['path'] = str(target)
    assert pin(target) == item['binding']
for item in inputs['runtime_and_standard']:
    assert pin(item['path']) == {k: item[k] for k in ['bytes', 'sha256', 'git_blob_sha1', 'mode']}
    assert Path(item['path']).stat().st_mode & 0o777 == item['permissions']
module = inputs['module']
source = root / 'source' / (module + '.lean')
audit = root / 'source' / (module + 'Audit.lean')
source.write_text(data['source'])
audit.write_bytes((old / 'source' / audit.name).read_bytes())
assert pin(source) == data['source_binding']
assert pin(audit) == data['audit_binding']
for kind, path in [('source', source), ('audit', audit)]:
    path.chmod(inputs['sources'][kind]['permissions'])
    inputs['sources'][kind]['path'] = str(path)
    inputs['sources'][kind]['binding'] = pin(path)
inputs['source_commit'] = data['source_commit']
inputs['source_readback'] = data['source_readback']
inputs['search_path']['LEAN_PATH'] = inputs['search_path']['LEAN_PATH'].replace(str(old / 'objects'), str(root / 'objects'))
restored = json.loads(json.dumps(inputs))
restored['source_commit'] = old_inputs['source_commit']
restored['source_readback'] = old_inputs['source_readback']
restored['search_path'] = old_inputs['search_path']
restored['sources'] = old_inputs['sources']
for new, previous in zip(restored['objects'], old_inputs['objects']):
    new['path'] = previous['path']
assert restored == old_inputs
history = json.loads((old / 'PRIOR_ATTEMPT_HISTORY.json').read_text())
history['scope'] = 'One retry after the exact two carry-zero alias normalizations; first failed attempt retained'
history['prior_consumed_seconds'] = '16.360649335'
history['prior_current_candidate_attempts'] = 1
history['first_failure'] = dict(commit=data['failure_commit'], readback=data['failure_readback'], session=50197,
    report=pin(old / 'LEAN_VERIFICATION.json'), log=pin(old / '01_compile.log'), object=None,
    replay=False, literal_audit=False, failed_sorryAx_rejected=True)
authority = json.loads((old / 'PRELAUNCH_AUTHORITY.json').read_text())
authority.update(status='DISABLED_PENDING_GENUINE_REPAIR_PEER_AND_ROOT_CONTROL_REVIEW', native_enabled=False,
    task=data['claim'], source_commit=data['source_commit'], source_readback=data['source_readback'],
    root_review_complete=False, new_processes_allowed=0, proposed_maximum_processes=3,
    actual_native_session=None, prior_component_seconds='16.360649335',
    approved_preparation=None, approved_readback=None, current_root_control_review=None,
    genuine_source_review=None, genuine_source_readback=None)
authority['source_recurrence_scope_separate']['fence'] = 7
write_json(root / 'INPUT_BINDINGS.json', inputs)
write_json(root / 'PRIOR_ATTEMPT_HISTORY.json', history)
write_json(root / 'PRELAUNCH_AUTHORITY.json', authority)
(root / 'verify_three_stages.py').write_text(data['runner'])
(root / 'reference' / 'FIRST_EXECUTED_RUNNER.py').write_text(before_runner)
(root / 'reference' / 'FIRST_LEAN_VERIFICATION.json').write_bytes((old / 'LEAN_VERIFICATION.json').read_bytes())
(root / 'reference' / 'FIRST_COMPILE.log').write_bytes((old / '01_compile.log').read_bytes())
write_json(root / 'RUNNER_DELTA.json', dict(changes=data['runner_changes'], exact_inverse=True,
    before=data['old_runner_binding'], after=pin(root / 'verify_three_stages.py'), ast_valid=True,
    native_limits_and_stage_logic_unchanged=True))
write_json(root / 'INPUT_BINDING_DELTA.json', dict(before=data['old_bindings_binding'], after=pin(root / 'INPUT_BINDINGS.json'),
    allowed_changes=['source commit/readback', 'source binding', 'isolated object/source paths', 'LEAN_PATH object directory'],
    exact_inverse=True, objects_unchanged=70, runtime_and_standard_unchanged=1476, literal_audit_unchanged=True))
write_json(root / 'PHYSICAL_REVIEW.json', dict(status='PASS_DISABLED_DATA_ONLY', input_objects=70,
    standard_objects=1471, runtime_components=5, source_files=2, source=data['source_binding'], audit=data['audit_binding'],
    input_binding_exact=True, runner_exact_two_inverse=True, native_processes_started=0,
    fresh_output_absent=not (root / 'objects' / (module + '.olean')).exists(),
    activation_absent=not (root / 'ACTIVATION_CONSUMED.json').exists(),
    report_absent=not (root / 'LEAN_VERIFICATION.json').exists(),
    failed_attempt_preserved=True, hardlinks_only_for_unchanged_read_only_inputs=True, P196='UNDECIDED'))
write_json(root / 'PREPARATION_SCOPE.json', dict(status='DISABLED', source_commit=data['source_commit'],
    source_readback=data['source_readback'], first_failure=data['failure_commit'], failure_readback=data['failure_readback'],
    prior_component_seconds='16.360649335', unchanged_parent_seconds_separate='155.096689046',
    no_native=True, one_retry_only=True, stop_on_first_failure=True,
    peer_pending=True, root_enable_pending=True, P196='UNDECIDED'))
print(json.dumps(dict(status='PASS_DISABLED_DATA_ONLY', root=str(root), objects=70, runtime=1476,
    source=pin(source), audit=pin(audit), runner=pin(root / 'verify_three_stages.py'), native_processes=0)))
