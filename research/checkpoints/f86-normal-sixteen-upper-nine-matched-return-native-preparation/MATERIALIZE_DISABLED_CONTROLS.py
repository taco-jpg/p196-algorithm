from pathlib import Path
from decimal import Decimal
import ast, copy, hashlib, json, os, stat, time

root = Path(__file__).resolve().parent
cfg = json.loads((root / 'PREPARATION_CONFIG.json').read_text())
baseline = Path(cfg['baseline'])
packet = Path(cfg['source_packet'])
assert not (root / 'ACTIVATION_CONSUMED.json').exists()
assert not (root / 'LEAN_VERIFICATION.json').exists()

def pin(path):
    p = Path(path)
    n = p.stat().st_size
    s = hashlib.sha256()
    g = hashlib.sha1(b'blob ' + str(n).encode() + b'\0')
    with p.open('rb') as f:
        for b in iter(lambda: f.read(1048576), b''):
            s.update(b)
            g.update(b)
    return dict(bytes=n, sha256=s.hexdigest(), git_blob_sha1=g.hexdigest(), mode='100644')

def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == data, str(path)
    else:
        with path.open('xb') as f:
            f.write(data)

def save(path, data):
    write(path, (json.dumps(data, indent=2) + '\n').encode())

started = time.monotonic_ns()
assert pin(baseline / 'verify_three_stages.py') == cfg['baseline_runner']
ast.parse((root / 'verify_three_stages.py').read_text())
old = json.loads((baseline / 'INPUT_BINDINGS.json').read_text())
old_report = json.loads((baseline / 'LEAN_VERIFICATION.json').read_text())
old_history = json.loads((baseline / 'PRIOR_ATTEMPT_HISTORY.json').read_text())
old_checked = json.loads((baseline / 'CHECKED_PUBLICATION_COMPLETE.json').read_text())
cone = json.loads((packet / 'DECLARED_IMPORT_CONE.json').read_text())
assert old_report['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
assert len(old_report['stages']) == old_report['native_processes_started'] == 3
assert all(x['returncode'] == 0 and not x['timed_out'] for x in old_report['stages'])
assert old_report['all_component_seconds'] == cfg['parent_all_component_seconds']
assert Decimal(old_report['prior_consumed_seconds']) == Decimal(cfg['parent_failed_seconds'])
assert old_report['current_charge_seconds'] == cfg['parent_successful_retry_seconds']
assert Decimal(cfg['parent_failed_seconds']) + Decimal(cfg['parent_successful_retry_seconds']) == Decimal(cfg['parent_all_component_seconds'])
assert old_checked['candidate']['commit'] == cfg['parent_checked']
assert old_checked['readback']['commit'] == cfg['parent_readback']
assert len(old['objects']) == 66 and len(old['runtime_and_standard']) == 1476
assert cone['count'] == len(cone['objects']) == 67
assert cone['objects'][:66] == old['objects']
assert cone['objects'][-1]['module'] == 'NormalSixteenUpperNineAncestorRun'
assert cone['objects'][-1]['binding'] == old_report['generated_objects']['NormalSixteenUpperNineAncestorRun'] == old_checked['object']
claim = cfg['current_native_claim']
assert (claim['taskId'], claim['agentNumber'], claim['owner'], claim['fence'], claim['status']) == (
    'p196-f86-normal-sixteen-upper-nine-matched-return', 468, 'bowen', 1, 'active')
assert claim['resultEventId'] is None

objects = root / 'objects'
sources = root / 'source'
reference = root / 'reference'
objects.mkdir(exist_ok=True)
sources.mkdir(exist_ok=True)
reference.mkdir(exist_ok=True)
rows, links = [], []
for item in cone['objects']:
    if 'permissions' not in item:
        assert item == cone['objects'][-1] and item['module'] == 'NormalSixteenUpperNineAncestorRun'
        item = copy.deepcopy(item)
        item['permissions'] = 0o644
    original = Path(item['path'])
    target = objects / (item['module'].replace('.', '/') + '.olean')
    assert stat.S_ISREG(original.stat().st_mode) and pin(original) == item['binding'], str(original)
    assert original.stat().st_mode & 0o777 == item['permissions'], str(original)
    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.exists():
        os.link(original, target)
    assert (target.stat().st_dev, target.stat().st_ino) == (original.stat().st_dev, original.stat().st_ino)
    assert pin(target) == item['binding']
    current = copy.deepcopy(item)
    current['path'] = str(target)
    rows.append(current)
    links.append(dict(module=item['module'], original_path=str(original), path=str(target),
        binding=item['binding'], permissions=item['permissions'], method='same_device_hardlink', same_inode=True))
assert len(rows) == len({x['module'] for x in rows}) == 67
assert not (objects / (cfg['module'] + '.olean')).exists()
source_rows = {}
for key, relative in [('source', cfg['source_file']), ('audit', cfg['audit_file'])]:
    original = packet / relative
    name = Path(relative).name
    target = sources / name
    assert pin(original) == cfg[key]
    write(target, original.read_bytes())
    target.chmod(0o444)
    assert pin(target) == cfg[key]
    source_rows[key] = dict(path=str(target), relative_path=name, binding=cfg[key], permissions=0o444)
for x in old['runtime_and_standard']:
    assert pin(x['path']) == {k: x[k] for k in ['bytes', 'sha256', 'git_blob_sha1', 'mode']}, x['path']
    assert Path(x['path']).stat().st_mode & 0o777 == x['permissions'], x['path']
imports = [line[7:].strip() for line in (sources / (cfg['module'] + '.lean')).read_text().splitlines() if line.startswith('import ')]
assert imports == cfg['explicit_imports'] == ['NormalSixteenUpperNineAncestorRun']
inputs = copy.deepcopy(old)
inputs.update(module=cfg['module'], source_commit=cfg['source_commit'], source_readback=cfg['source_readback'],
    objects=rows, sources=source_rows, explicit_imports=imports, explicit_project_imports=imports)
inputs['search_path']['LEAN_PATH'] = str(objects) + ':' + old['search_path']['LEAN_PATH'].split(':')[1]
save(root / 'INPUT_BINDINGS.json', inputs)
history = dict(schema=1, scope='First native attempt of the distinct upper-nine matched-return theorem',
    prior_consumed_seconds='0', cost_reset=False, prior_current_candidate_attempts=0,
    parent_checked=cfg['parent_checked'], parent_readback=cfg['parent_readback'],
    parent_all_component_seconds_separate=cfg['parent_all_component_seconds'],
    parent_failed_seconds_included=cfg['parent_failed_seconds'],
    parent_successful_retry_seconds_included=cfg['parent_successful_retry_seconds'],
    parent_failure_not_added_twice=True, retained_parent_history=old_history,
    parent_report=pin(baseline / 'LEAN_VERIFICATION.json'), accepted_parent_stages_rerun=0,
    old_failures_and_checked_components_retained=True)
save(root / 'PRIOR_ATTEMPT_HISTORY.json', history)
save(root / 'ACTUAL_NATIVE_CLAIM.json', dict(schema=1, task=claim, custody_only=True, native_authority=False))
authority = dict(schema=1, status='DISABLED_PENDING_GENUINE_SOURCE_REVIEW_AND_ROOT_CURRENT_GRANT',
    native_enabled=False, agent=468, fence=1, task=claim, source_commit=cfg['source_commit'],
    source_readback=cfg['source_readback'], runner=pin(root / 'verify_three_stages.py'), runner_file='verify_three_stages.py',
    new_processes_allowed=3, one_attempt_only=True, stop_on_first_failure=True, root_review_complete=False,
    root_review_file=None, source_review=None, limits=cfg['limits'], prior_consumed_seconds='0',
    parent_all_component_seconds_separate=cfg['parent_all_component_seconds'], accepted_parent_reruns_allowed=0,
    activation_blockers=['Genuine current source review', 'Exact current Root controls review and explicit grant',
        'Immutable enabled prelaunch and complete whole readback'], canonical_admission=False, P196='UNDECIDED')
save(root / 'PRELAUNCH_AUTHORITY.json', authority)
save(root / 'PRELAUNCH_PUBLICATION.json', dict(schema=1, status='BLOCKED_PENDING_CURRENT_ROOT_APPROVAL', commit=None,
    runner=pin(root / 'verify_three_stages.py'), inputs=pin(root / 'INPUT_BINDINGS.json'),
    authority=pin(root / 'PRELAUNCH_AUTHORITY.json'), history=pin(root / 'PRIOR_ATTEMPT_HISTORY.json'),
    native_enabled=False, new_object=None, new_stages=[]))
for dest, src in {
    'PARENT_VERIFY_THREE_STAGES.py': 'verify_three_stages.py',
    'PARENT_INPUT_BINDINGS.json': 'INPUT_BINDINGS.json',
    'PARENT_PRIOR_ATTEMPT_HISTORY.json': 'PRIOR_ATTEMPT_HISTORY.json',
    'PARENT_LEAN_VERIFICATION.json': 'LEAN_VERIFICATION.json',
    'PARENT_CHECKED_PUBLICATION_COMPLETE.json': 'CHECKED_PUBLICATION_COMPLETE.json',
    'PARENT_PRELAUNCH_PUBLICATION_COMPLETE.json': 'PRELAUNCH_PUBLICATION_COMPLETE.json',
    'PARENT_FIRST_LEAN_VERIFICATION.json': 'reference/FIRST_LEAN_VERIFICATION.json',
    'PARENT_FIRST_COMPILE.log': 'reference/FIRST_COMPILE.log',
}.items():
    write(reference / dest, (baseline / src).read_bytes())
for name in ['PUBLIC_INTERFACES.json', 'SOURCE_SCOPE.json', 'DECLARED_IMPORT_CONE.json']:
    write(reference / ('SOURCE_' + name), (packet / name).read_bytes())
for name in ['SOURCE_READBACK.json', 'FINAL_HANDOFF.json']:
    write(reference / ('SOURCE_' + name), (Path(cfg['source_readback_local']) / name).read_bytes())
save(root / 'EXACT_INPUT_DELTA.json', dict(schema=1, baseline=pin(baseline / 'INPUT_BINDINGS.json'),
    current=pin(root / 'INPUT_BINDINGS.json'), inherited_count=66, current_count=67,
    all66_rows_unchanged_except_absolute_overlay_path=True, added_object=cone['objects'][-1],
    added_object_permissions=0o644, added_permission_basis='Observed and explicitly verified regular checked parent object; declared cone omitted this field',
    all1476_runtime_rows_identical=True, source=cfg['source'], audit=cfg['audit'],
    old_explicit_imports=old['explicit_imports'], current_explicit_imports=imports,
    current_claim_fence=1, native_execution=False))
save(root / 'ZERO_CURRENT_NATIVE_LEDGER.json', dict(schema=1, current_native_processes_started=0,
    current_object=None, current_stages=[], current_attempts=0, prior_current_charge_seconds='0',
    parent_total_seconds_separate=cfg['parent_all_component_seconds'],
    parent_failed_seconds_included=cfg['parent_failed_seconds'], provider_calls=0,
    accepted_parent_reruns=0, canonical_pool_admission=False, P196='UNDECIDED'))
save(root / 'PHYSICAL_INPUT_READBACK.json', dict(schema=1,
    status='PASS_EXACT67_HARDLINKS_1471_STANDARD_5_RUNTIME_CURRENT_SOURCE_NO_NATIVE',
    input_map=pin(root / 'INPUT_BINDINGS.json'), objects=links, object_count=67,
    standard_count=1471, runtime_count=5, all1476_fingerprints_and_permissions_verified=True,
    source=cfg['source'], audit=cfg['audit'], cpu2_available=2 in os.sched_getaffinity(0),
    affinity=sorted(os.sched_getaffinity(0)), prior_object_permissions_unchanged=True,
    elapsed_ns=time.monotonic_ns() - started, current_native_processes_started=0,
    whole5145_runtime_equivalence_claimed=False))
print(json.dumps(dict(status='PASS_DISABLED_FIRST_NATIVE_MATERIALIZATION', input_map=pin(root / 'INPUT_BINDINGS.json'),
    physical=pin(root / 'PHYSICAL_INPUT_READBACK.json'), objects=67, standard=1471, runtime=5,
    current_native=0, current_object=None, enabled=False), indent=2))
