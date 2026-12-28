from pathlib import Path
import hashlib, json, os, shutil

root = Path(__file__).resolve().parent
prior = Path('/workspace/scratch/root468-lower-matched-exit-return167-core-tactic-correction/native')
native = root / 'native'
native.mkdir(exist_ok=False)

def pin(p):
    p = Path(p)
    n = p.stat().st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b'blob ' + str(n).encode() + b'\0')
    with p.open('rb') as f:
        for block in iter(lambda: f.read(1048576), b''):
            sha.update(block)
            git.update(block)
    return {'bytes': n, 'sha256': sha.hexdigest(), 'git_blob_sha1': git.hexdigest(), 'mode': '100644'}

def save(p, data):
    p.write_text(json.dumps(data, indent=2) + '\n')

inputs = json.loads((prior / 'INPUT_BINDINGS.json').read_text())
original_runtime = json.loads(json.dumps(inputs['runtime_and_standard']))
objects = native / 'objects'
objects.mkdir()
current = []
for item in inputs['objects']:
    row = json.loads(json.dumps(item))
    relative = item.get('relative_path') or item['module'].replace('.', '/') + '.olean'
    target = objects / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    os.link(item['path'], target)
    assert pin(target) == item['binding']
    assert target.stat().st_mode & 0o777 == item['permissions']
    row.update(path=str(target), restoration_source=item['path'], relative_path=relative)
    current.append(row)
assert len(current) == len({row['module'] for row in current}) == 62
assert len(original_runtime) == 1476

module = 'LowerNineMatchedExitReturn'
source = native / 'source'
source.mkdir()
sources = {}
for kind, name in [('source', module + '.lean'), ('audit', module + 'Audit.lean')]:
    shutil.copy2(root / 'packet' / name, source / name)
    sources[kind] = {'path': str(source / name), 'relative_path': name,
                     'binding': pin(source / name), 'permissions': (source / name).stat().st_mode & 0o777}
publication = json.loads((root / 'PUBLICATION_COMPLETE.json').read_text())
readback = json.loads((root / 'READBACK_COMPLETE.json').read_text())
assert publication['commit'] == 'c3fdb8cff47b8395f8be0f5af924dfbffb4efb0a'
assert readback['commit'] == '1279118f3183999a36aeda7dc162f5316426a57e'
assert sources['source']['binding']['sha256'] == '9c50fedf1e459e2584a8647e6d9bf2f703787ae3aa86bba0f3f42f027a973229'
assert sources['audit']['binding'] == inputs['sources']['audit']['binding']
inputs.update(status='DISABLED_SCALAR_CASE_RETRY_PREPARATION', source_commit=publication['commit'],
              source_root=publication['root'], source_readback=readback['commit'],
              source_readback_root=readback['root'], objects=current, sources=sources,
              object_count=62, native_processes_started=0)
inputs['search_path']['LEAN_PATH'] = str(objects) + ':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'
assert inputs['runtime_and_standard'] == original_runtime
save(native / 'INPUT_BINDINGS.json', inputs)

history = json.loads((prior / 'PRIOR_ATTEMPT_HISTORY.json').read_text())
last = json.loads((prior / 'LEAN_VERIFICATION.json').read_text())
assert last['status'] == 'FAILED' and last['native_processes_started'] == 1
assert not last['generated_objects']
assert last['full_history_cost_lower_bound_seconds'] == '254.30843240899588'
assert last['comparable_native_history_seconds'] == '172.13242035499588'
before_history = json.loads(json.dumps(history))
history.update(prior_native_attempts=history['prior_native_attempts'] + 1,
               prior_comparable_native_seconds=last['comparable_native_history_seconds'],
               prior_full_history_lower_bound_seconds=last['full_history_cost_lower_bound_seconds'])
history['first_matched_return_failure'] = {
    'commit': '3ff186ba57bfda6c39d68cbcbea5233dd0731cff',
    'readback': '46709f6aae8299e3472007d43b46a07653cf0772',
    'session': 9911, 'source': last['source_commit'], 'returncode': 1,
    'stage_charge_seconds': last['current_charge_seconds'],
    'full_wrapper_seconds': last['current_full_wrapper_seconds'],
    'comparable_native_seconds': last['current_comparable_native_seconds'],
    'before_history': before_history, 'report_binding': pin(prior / 'LEAN_VERIFICATION.json'),
    'object': None, 'replay_started': False, 'audit_started': False,
    'failed_sorryAx_rejected': True}
save(native / 'PRIOR_ATTEMPT_HISTORY.json', history)

before = (prior / 'verify_three_stages.py').read_text()
after = before
changes = [
    ('2bc1562c226bd472a621f85cf8fa8d625d440e66', publication['commit']),
    ('230.15121409299588', '254.30843240899588'),
    ('162.18757668499588', '172.13242035499588')]
for old, new in changes:
    assert after.count(old) == 1, (old, after.count(old))
    after = after.replace(old, new, 1)
inverse = after
for old, new in reversed(changes):
    assert inverse.count(new) == 1, (new, inverse.count(new))
    inverse = inverse.replace(new, old, 1)
assert inverse == before
(native / 'verify_three_stages.py').write_text(after)
delta = {'schema': 1, 'baseline_runner': pin(prior / 'verify_three_stages.py'),
         'current_runner': pin(native / 'verify_three_stages.py'), 'exact_changes': changes,
         'complete_inverse': True, 'resource_limits_unchanged': True,
         'baseline_failure': '3ff186ba57bfda6c39d68cbcbea5233dd0731cff', 'native_processes_started': 0}
save(native / 'RUNNER_EXACT_DELTA.json', delta)
scope = {'schema': 1, 'status': 'DISABLED_SCALAR_CASE_RETRY_PREPARATION',
         'source': publication, 'source_readback': readback,
         'genuine_current_source_review': 'a7e19ac81aea1cda031b1e609511de79202a358f',
         'genuine_current_source_review_readback': '50f9aed9a7f35ede71e7db26c3a9e5c90224f133',
         'objects_physical_exact': 62, 'runtime1476_map_reused_exact': True,
         'runner_inverse_changes': 3, 'current_source_files': sources,
         'prior_comparable_native_seconds': '172.13242035499588',
         'prior_full_history_lower_bound_seconds': '254.30843240899588',
         'historical_first_wrapper_overhead': 'UNKNOWN', 'cost_reset': False,
         'authority_present': False, 'native_processes_started': 0, 'P196': 'UNDECIDED'}
save(native / 'PREPARATION_SCOPE.json', scope)
packet = native / 'preparation_packet'
packet.mkdir()
for name in ['INPUT_BINDINGS.json', 'PRIOR_ATTEMPT_HISTORY.json', 'verify_three_stages.py',
             'RUNNER_EXACT_DELTA.json', 'PREPARATION_SCOPE.json']:
    shutil.copy2(native / name, packet / name)
for row in sources.values():
    shutil.copy2(row['path'], packet / Path(row['path']).name)
shutil.copy2(__file__, packet / 'PREPARE_RETRY.py')
manifest = {p.name: pin(p) for p in sorted(packet.iterdir()) if p.is_file()}
save(native / 'PREPARATION_MANIFEST.json', manifest)
print(json.dumps({'files': len(manifest), 'objects': 62, 'runner': pin(native / 'verify_three_stages.py'),
                  'inputs': pin(native / 'INPUT_BINDINGS.json'), 'disabled': True}))
