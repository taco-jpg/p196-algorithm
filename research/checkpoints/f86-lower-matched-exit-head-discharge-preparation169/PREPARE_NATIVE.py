from pathlib import Path
import hashlib, json, os, shutil

root = Path(__file__).resolve().parent
prior = Path('/workspace/scratch/root468-lower-return-scalar-cases168/native')
selected = Path('/workspace/scratch/root468-lower-head-resolved168/packet')
native = root / 'native'
native.mkdir(exist_ok=False)
def pin(p):
    p = Path(p); n = p.stat().st_size
    sha = hashlib.sha256(); git = hashlib.sha1(b'blob ' + str(n).encode() + b'\0')
    with p.open('rb') as f:
        for b in iter(lambda: f.read(1048576), b''):
            sha.update(b); git.update(b)
    return {'bytes': n, 'sha256': sha.hexdigest(), 'git_blob_sha1': git.hexdigest(), 'mode': '100644'}
def save(p, obj):
    p.write_text(json.dumps(obj, indent=2) + '\n')
inputs = json.loads((prior / 'INPUT_BINDINGS.json').read_text())
last = json.loads((prior / 'LEAN_VERIFICATION.json').read_text())
assert last['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
context = json.loads((root / 'HEAD_PREPARATION_CONTEXT.json').read_text())
objects = native / 'objects'; objects.mkdir(); current = []
for item in inputs['objects']:
    row = json.loads(json.dumps(item)); relative = item.get('relative_path') or item['module'].replace('.', '/') + '.olean'
    target = objects / relative; target.parent.mkdir(parents=True, exist_ok=True)
    os.link(item['path'], target)
    assert pin(target) == item['binding']
    row.update(path=str(target), relative_path=relative, restoration_source=item['path']); current.append(row)
old_module = 'LowerNineMatchedExitReturn'
supplier = prior / 'objects' / (old_module + '.olean'); target = objects / supplier.name
os.link(supplier, target); assert pin(target) == last['generated_objects'][old_module]
current.append({'module': old_module, 'relative_path': target.name, 'path': str(target), 'restoration_source': str(supplier),
                'binding': pin(target), 'permissions': target.stat().st_mode & 0o777,
                'checked_commit': context['parent_checked']['source']['commit'],
                'readback_commit': context['parent_checked']['readback']['commit']})
assert len(current) == len({x['module'] for x in current}) == 63
module = 'LowerNineMatchedExitHeadResolved'; source = native / 'source'; source.mkdir(); sources = {}
for kind, name in [('source', module + '.lean'), ('audit', module + 'Audit.lean')]:
    shutil.copy2(selected / name, source / name)
    sources[kind] = {'path': str(source / name), 'relative_path': name, 'binding': pin(source / name),
                     'permissions': (source / name).stat().st_mode & 0o777}
assert sources['source']['binding']['sha256'] == '3555d639f5137b9c4fc24958482315d4e895dca3d74888fda49467e42a989143'
assert sources['audit']['binding']['sha256'] == '330fa80ad57fa1331261ff4da6cd3897efd884a17fc521dd27f37df340f19a4b'
inputs.update(status='DISABLED_HEAD_DISCHARGE_PREPARATION', source_commit='72c344c9828bfd197202fef751443fc28bc52950',
              source_root='research/checkpoints/f86-lower-matched-exit-existing-head-guard-discharge168',
              source_readback='eccc3957dc119e234518d89ab488df7b1ad3e535',
              source_readback_root='research/checkpoints/f86-lower-matched-exit-existing-head-guard-discharge168-readback',
              module=module, object_count=63, objects=current, sources=sources, native_processes_started=0,
              explicit_imports=[old_module], explicit_project_imports=[old_module])
inputs['search_path']['LEAN_PATH'] = str(objects) + ':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'
save(native / 'INPUT_BINDINGS.json', inputs)
history = json.loads((prior / 'PRIOR_ATTEMPT_HISTORY.json').read_text())
history.update(prior_native_attempts=history['prior_native_attempts'] + 1,
               prior_full_history_lower_bound_seconds=last['full_history_cost_lower_bound_seconds'],
               prior_comparable_native_seconds=last['comparable_native_history_seconds'])
history['last_checked_matched_return'] = {'commit': context['parent_checked']['source']['commit'],
    'readback': context['parent_checked']['readback']['commit'], 'session': 66072, 'stages': 3,
    'full_wrapper_seconds': last['current_full_wrapper_seconds'], 'comparable_native_seconds': last['current_comparable_native_seconds'],
    'object': last['generated_objects'][old_module], 'report_binding': pin(prior / 'LEAN_VERIFICATION.json')}
save(native / 'PRIOR_ATTEMPT_HISTORY.json', history)
before = (prior / 'verify_three_stages.py').read_text(); after = before
changes = [("len(inputs['objects'])==62", "len(inputs['objects'])==63"),
           ("'input_objects':62", "'input_objects':63"),
           ('c3fdb8cff47b8395f8be0f5af924dfbffb4efb0a', '72c344c9828bfd197202fef751443fc28bc52950'),
           ("module=='LowerNineMatchedExitReturn'", "module=='LowerNineMatchedExitHeadResolved'"),
           ("['LowerNineFiniteMatchedExit']", "['LowerNineMatchedExitReturn']"),
           ('254.30843240899588', '302.58634452699588'), ('172.13242035499588', '202.07229618299588'),
           ("names=['same_lower_first_matched_exit_return','same_u26_nine_one_fourteen_lower_matched_exit_return']",
            "names=['same_u26_nine_one_fourteen_lower_matched_exit_head_resolved']"),
           ('P196.Research.LowerNineMatchedExitReturn.', 'P196.Research.LowerNineMatchedExitHeadResolved.')]
for old, new in changes:
    assert after.count(old) == 1, (old, after.count(old)); after = after.replace(old, new, 1)
inverse = after
for old, new in reversed(changes):
    assert inverse.count(new) == 1, (new, inverse.count(new)); inverse = inverse.replace(new, old, 1)
assert inverse == before
(native / 'verify_three_stages.py').write_text(after)
save(native / 'RUNNER_EXACT_DELTA.json', {'schema': 1, 'baseline_runner': pin(prior / 'verify_three_stages.py'),
     'current_runner': pin(native / 'verify_three_stages.py'), 'exact_changes': changes, 'complete_inverse': True,
     'same_cpu0_three60wall_60cpu_8gib_64mib': True, 'native_processes': 0})
save(native / 'PREPARATION_SCOPE.json', {'schema': 1, 'status': 'DISABLED_PREPARATION', 'source_context': context,
     'objects': 63, 'runtime_map': 1476, 'parent_private_proof_repair_changes_no_public_type': True,
     'source_and_audit_unchanged': True, 'all_failed_costs_retained': True, 'cost_reset': False,
     'prior_full_history_lower_bound_seconds': '302.58634452699588',
     'prior_comparable_native_seconds': '202.07229618299588', 'native_processes': 0, 'P196': 'UNDECIDED'})
packet = native / 'preparation_packet'; packet.mkdir()
for name in ['INPUT_BINDINGS.json', 'PRIOR_ATTEMPT_HISTORY.json', 'verify_three_stages.py', 'RUNNER_EXACT_DELTA.json', 'PREPARATION_SCOPE.json']:
    shutil.copy2(native / name, packet / name)
for row in sources.values():
    shutil.copy2(row['path'], packet / Path(row['path']).name)
shutil.copy2(__file__, packet / 'PREPARE_NATIVE.py')
manifest = {p.name: pin(p) for p in sorted(packet.iterdir()) if p.is_file()}
save(native / 'PREPARATION_MANIFEST.json', manifest)
print(json.dumps({'files': len(manifest), 'objects': 63, 'runner': pin(native / 'verify_three_stages.py'), 'inputs': pin(native / 'INPUT_BINDINGS.json')}))
