#!/usr/bin/env python3
"""Copy one accepted prefix from a failed gate; replace one unaccepted source.
No compiler/checker call; original receipts and recovery records are retained.
Audit scripts use a local alias while their original process paths remain bound.
"""
from pathlib import Path, PurePosixPath
import base64, gzip, hashlib, io, json, re, runpy

SELECTED = [
    'P196.UniformSixRelaxationProbe.SharedPredecessorSixWithGap',
]
MAX_OBJECT = 32 * 1024 * 1024

def digest(data): return hashlib.sha256(data).hexdigest()

def relative(member):
    p = PurePosixPath(member)
    assert member and not p.is_absolute() and '..' not in p.parts and '\\' not in member
    return p

def checked_file(path, pin):
    path = Path(path)
    assert path.is_file() and not path.is_symlink()
    assert Path.cwd().resolve() in path.resolve().parents
    data = path.read_bytes()
    assert len(data) == pin['bytes'] and digest(data) == pin['sha256']
    return data

def write_new(path, data):
    path = Path(path); assert not path.exists() and not path.is_symlink()
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream: stream.write(data)
    path.chmod(0o444)

def semantic_pair(row):
    return {key: row[key] for key in ('source', 'source_sha256', 'object', 'object_sha256', 'imports')}

def previous_helper(c):
    spec = c['accepted_literal']['baseline_helper']
    checked_file(spec['path'], spec)
    return runpy.run_path(spec['path'])

def baseline(c):
    spec = c['accepted_literal']
    old = json.loads(checked_file(spec['baseline_pins']['path'], spec['baseline_pins']))
    repair = spec['failed_source_replacement']
    assert len(old['modules']) == 145 and len(old['files']) == 472
    assert old['target_order'] == SELECTED + ['P196.UniformSixRelaxationProbe.EvenEightSixteenFreeInlets']
    assert repair['module'] == 'P196.UniformSixRelaxationProbe.EvenEightSixteenFreeInlets'
    assert repair['source'] == old['targets'][repair['module']]['source']
    assert repair['source'] not in {row['source'] for row in old['modules'].values()}
    assert old['targets'][repair['module']]['object'] not in old['files']
    assert old['files'][repair['source']] == repair['old_file']
    assert c['files'][repair['source']] == repair['new_file']
    assert spec['selected'] == SELECTED
    for key in ('base', 'delta', 'artifact_recovery', 'restored_files',
                'accepted_portable', 'accepted_local_pairs', 'accepted_six', 'accepted_stationary'):
        assert c[key] == old[key], ('Original copy transport changed', key)
    for name, row in old['modules'].items():
        assert c['modules'][name] == row, ('Original145 accepted pair changed', name)
    for member, row in old['files'].items():
        if member != repair['source']:
            assert c['files'][member] == row, ('Original input changed', member)
    for member, row in old['new_sources'].items():
        if member != repair['source']:
            assert c['new_sources'][member] == row
    assert set(c['modules']) - set(old['modules']) == set(SELECTED)
    assert len(c['modules']) == 146 and len(c['targets']) == len(c['target_order']) == 3
    assert set(c['targets']) & set(old['targets']) == {repair['module']}
    previous_target, new_target = old['targets'][repair['module']], c['targets'][repair['module']]
    for key in ('source', 'object', 'imports', 'endpoints'):
        assert previous_target[key] == new_target[key]
    assert previous_target['source_sha256'] == repair['old_file']['sha256']
    assert new_target['source_sha256'] == repair['new_file']['sha256']
    expected = dict(old['files'])
    expected[repair['source']] = repair['new_file']
    for name in SELECTED:
        row = c['modules'][name]
        assert row['object'] not in expected
        expected[row['object']] = c['files'][row['object']]
        assert expected[row['source']] == c['files'][row['source']]
    for name, row in c['targets'].items():
        if name == repair['module']:
            assert row['source'] in expected
        else:
            assert row['source'] not in expected
            expected[row['source']] = c['files'][row['source']]
    assert c['files'] == expected and len(expected) == 475
    return old

def raw_material(c):
    spec = c['accepted_literal']
    root = Path(*relative(spec['public_root']).parts)
    return {name: checked_file(root.joinpath(*relative(name).parts), pin)
            for name, pin in spec['files'].items()}

def common_target(c, name, row, master, target, pins, blobs, audit_axioms):
    assert target == master['targets'][name]
    assert master['status'] in ('passed', 'failed') and master['completed_utc']
    assert name in master['completed_targets']
    assert target['module'] == name and target['status'] == 'passed' and target['stage'] == 'complete'
    assert all(target[k] is True for k in ('source_unchanged', 'object_unchanged',
        'object_unchanged_after_replay', 'strict_object_and_replayed_object_identical'))
    assert master['compiler_sha256'] == c['expected_compiler_sha256']
    assert master['checker_sha256'] == c['expected_checker_sha256']
    assert master['checker_commit'] == c['checker_source_commit']
    assert row['source'] == 'sources/' + name.replace('.', '/') + '.lean'
    assert row['object'] == 'lib/' + name.replace('.', '/') + '.olean'
    assert target['source_sha256'] == row['source_sha256']
    assert target['object_sha256'] == row['object_sha256']
    original = pins['targets'][name]
    for key in ('source', 'source_sha256', 'object', 'imports'):
        assert row[key] == original[key]
    assert target['endpoints'] == original['endpoints']
    assert row['new_compilation'] is False
    assert target['axioms'] == target['build_axioms']
    assert target['source'].endswith('/' + row['source'])
    assert target['object'].endswith('/' + row['object'])
    for kind in ('build', 'replay', 'endpoint_audit'):
        action = target[kind]
        assert json.loads(blobs[action['name'] + '.json']) == action
        assert action['status'] == 'passed' and action['exit_code'] == 0 and not action['wall_timeout']
        assert action['LEAN_NUM_THREADS'] == '1' and len(action['cpu_affinity']) == 1
        assert action['LEAN_PATH'] == target['build']['LEAN_PATH']
        assert action['cpu_limit_seconds'] == 1200 and action['wall_limit_seconds'] == 1210
        assert action['address_space_limit_bytes'] == 8 * 1024**3
        assert digest(blobs[action['name'] + '.log']) == action['log_sha256']
    assert target['build']['command'][1:4] == ['-j1', '-DwarningAsError=true', '-o']
    assert target['build']['command'][-2:] == [target['object'], target['source']]
    assert target['replay']['command'][-1] == name and len(target['replay']['command']) == 2
    assert target['endpoint_audit']['command'][1:3] == ['-j1', '-DwarningAsError=true']
    assert target['endpoint_audit']['command'][0] == target['build']['command'][0]
    audit = blobs['audit.lean']
    assert digest(audit) == target['audit_source_sha256']
    assert audit == ('import ' + name + '\n' + ''.join(
        '#print axioms ' + endpoint + '\n' for endpoint in target['endpoints'])).encode()
    for kind in ('build', 'endpoint_audit'):
        assert audit_axioms(blobs[target[kind]['name'] + '.log'].decode(),
                            target['endpoints']) == target['axioms']
    source = blobs['source.lean']
    assert digest(source) == row['source_sha256']
    assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', source.decode(), re.M) == row['imports']
    return source

def decode_object(encoded, encoding, compressed_pin, object_pin):
    assert digest(encoded) == encoding['sha256'] and len(encoded) == encoding['bytes']
    compressed = base64.b64decode(b''.join(encoded.split()), validate=True)
    assert digest(compressed) == compressed_pin['sha256'] and len(compressed) == compressed_pin['bytes']
    assert compressed[:2] == b'\x1f\x8b' and compressed[4:8] == b'\0\0\0\0'
    assert 0 < object_pin['bytes'] <= MAX_OBJECT
    with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode='rb') as stream:
        obj = stream.read(MAX_OBJECT + 1)
        assert not stream.read(1)
    assert len(obj) == object_pin['bytes'] and digest(obj) == object_pin['sha256']
    return obj

def hosted_pair(c, name, spec, row, blobs, audit_axioms):
    master = json.loads(blobs['master.json'])
    target = json.loads(blobs['target.json'])
    pins = json.loads(blobs['source_pins.json'])
    published = json.loads(blobs['object.json'])
    manifest = json.loads(blobs['publication.json'])
    assert manifest['status'] == 'BYTES_PRESERVED_FROM_EXPLICIT_ACCEPTED_RECEIPTS'
    assert manifest['original_gate_status'] == master['status'] == spec['original_master_status']
    assert manifest['compiler_or_replay_invoked'] is False and manifest['new_mathematical_credit'] is False
    assert manifest['raw_receipts_preserved'] is True
    assert manifest['source_commit'] == master['source_commit'] == spec['source_commit']
    assert manifest['source_pins_sha256'] == master['manifest_sha256'] == digest(blobs['source_pins.json'])
    assert manifest['original_master_sha256'] == digest(blobs['master.json'])
    assert manifest['publication_helper_sha256'] == 'bbc69e609a9b98519cda5af1b029ab442c354934fc5405326d55a2ffef72c7f2'
    assert name in manifest['published'] and name not in manifest['not_published']
    assert published == manifest['published'][name]
    assert published['kind'] == 'new_target_already_verified' and published['selector'] == ['targets', name]
    assert published['module'] == name
    expected_dependencies = spec['original_dependency_count']
    assert master['modules'] == pins['modules'] and len(pins['modules']) == expected_dependencies
    assert master['target_source_bindings'] == pins['targets']
    index = spec['original_target_index']
    assert pins['target_order'][index] == name
    completed = master['completed_targets']
    assert completed == spec['original_completed_targets'] == SELECTED
    assert completed == pins['target_order'][:len(completed)]
    assert name in completed and master['status'] == 'failed'
    failed = master['targets'][spec['failed_module']]
    assert spec['failed_module'] == pins['target_order'][len(completed)]
    assert failed['status'] == 'failed' and failed['stage'] == 'strict_compile'
    assert failed['build']['exit_code'] == 1 and not failed['build']['wall_timeout']
    assert not any(key in failed for key in ('object_sha256', 'replay', 'endpoint_audit'))
    assert failed['source_sha256'] == c['accepted_literal']['failed_source_replacement']['old_file']['sha256']
    assert json.loads(blobs['failed-target.json']) == failed
    assert json.loads(blobs['failed-build.json']) == failed['build']
    assert digest(blobs['failed-build.log']) == failed['build']['log_sha256']
    assert digest(blobs['failed-source.lean']) == failed['source_sha256']
    assert target['completed_predecessors'] == pins['target_order'][:index]
    assert target['predecessor_objects'] == {
        p: master['targets'][p]['object_sha256']
        for p in target['completed_predecessors']}
    for p in target['completed_predecessors']:
        earlier = master['targets'][p]
        assert earlier['status'] == 'passed' and earlier['stage'] == 'complete'
        assert earlier['source_sha256'] == c['modules'][p]['source_sha256']
        assert earlier['object_sha256'] == c['modules'][p]['object_sha256']
    assert master['dependency_compilation'] is False and master['dependency_replays_repeated'] is False
    if master['status'] == 'passed':
        assert master['all_input_bytes_unchanged'] and master['strict_objects_and_replayed_objects_identical']
    for dependency, previous in pins['modules'].items():
        assert c['modules'][dependency] == previous
    source = common_target(c, name, row, master, target, pins, blobs, audit_axioms)
    assert published['source_sha256'] == row['source_sha256']
    assert published['object_sha256'] == row['object_sha256']
    assert published['original_source_path'] == target['source']
    assert published['original_object_path'] == target['object']
    assert published['axioms'] == target['axioms']
    for alias, original_member in spec['publication_members'].items():
        previous = manifest['files'][original_member]
        assert digest(blobs[alias]) == previous['sha256'] and len(blobs[alias]) == previous['bytes']
    evidence_paths = {item['original_path']: item for item in manifest['raw_evidence']}
    for kind in ('build', 'replay', 'endpoint_audit'):
        action = target[kind]
        assert action['LEAN_PATH'] == master['LEAN_PATH']
        assert evidence_paths[action['log']]['sha256'] == action['log_sha256']
    assert target['build']['command'][0] == master['compiler']
    assert target['replay']['command'] == [master['checker'], name]
    assert evidence_paths[target['endpoint_audit']['command'][-1]]['sha256'] == target['audit_source_sha256']
    assert published['encoding'] == 'gzip-mtime0-base64-lines'
    obj = decode_object(blobs['object.olean.gz.b64'],
        {'sha256': published['base64_sha256'], 'bytes': published['base64_bytes']},
        {'sha256': published['gzip_sha256'], 'bytes': published['gzip_bytes']},
        {'sha256': published['object_sha256'], 'bytes': published['object_bytes']})
    assert len(obj) == published['roundtrip_bytes'] and digest(obj) == published['roundtrip_sha256']
    return source, obj, master, target

def verified_material(c, audit_axioms):
    old = baseline(c); spec = c['accepted_literal']; material = raw_material(c)
    rows = []
    assert set(spec['pairs']) == set(SELECTED)
    for name in SELECTED:
        pair = spec['pairs'][name]; binding = c['modules'][name]
        blobs = {alias: material[member] for alias, member in pair['files'].items()}
        source, obj, master, target = hosted_pair(c, name, pair, binding, blobs, audit_axioms)
        for kind, data in (('source', source), ('object', obj)):
            assert c['files'][binding[kind]] == {'sha256': digest(data), 'bytes': len(data)}
        rows.append((name, source, obj, {
            'module': name, 'source_sha256': digest(source), 'object_sha256': digest(obj),
            'source_bytes': len(source), 'object_bytes': len(obj),
            'original_source_path': target['source'], 'original_object_path': target['object'],
            'original_master_sha256': digest(blobs['master.json']),
            'original_master_status': master['status'],
            'original_target_sha256': digest(blobs['target.json']),
            'original_target_status': target['status'],
            'original_compile_replay_audit_exit_codes': [target[k]['exit_code'] for k in ('build', 'replay', 'endpoint_audit')],
            'dependency_compiler_calls': 0, 'dependency_checker_calls': 0}))
    return old, material, rows

def stage(c, out, portable, recent, stationary, original_stage, download, file_sha, audit_axioms):
    record_path = out / 'accepted-gap-collector-recovery.json'
    record = {'status': 'running', 'selected': SELECTED,
        'dependency_compiler_calls': 0, 'dependency_checker_calls': 0,
        'original_receipts_rewritten': False, 'original_process_paths_changed': False}
    def save(): record_path.write_text(json.dumps(record, indent=2) + '\n')
    save()
    try:
        old, material, rows = verified_material(c, audit_axioms)
        payload, base_zip, delta_zip = previous_helper(c)['stage'](
            old, out, portable, recent, stationary, original_stage, download, file_sha, audit_axioms)
        evidence = out / 'accepted-gap-collector-evidence'
        for member, data in material.items():
            write_new(evidence.joinpath(*relative(member).parts), data)
        for name, source, obj, _ in rows:
            binding = c['modules'][name]; source_path = payload / binding['source']
            if source_path.exists():
                assert source_path.is_file() and not source_path.is_symlink()
                assert source_path.read_bytes() == source
            else:
                write_new(source_path, source)
            write_new(payload / binding['object'], obj)
        for name in c['target_order']:
            binding = c['targets'][name]; pin = c['new_sources'][binding['source']]
            assert pin['sha256'] == binding['source_sha256']
            assert pin['public_source_path'] == binding['public_source_path']
            source = checked_file(binding['public_source_path'], pin)
            destination = payload.joinpath(*relative(binding['source']).parts)
            repair = c['accepted_literal']['failed_source_replacement']
            if name == repair['module']:
                assert binding['source'] == repair['source']
                assert destination.is_file() and not destination.is_symlink()
                previous = destination.read_bytes()
                assert len(previous) == repair['old_file']['bytes'] and digest(previous) == repair['old_file']['sha256']
                history = out / 'unaccepted-source-history' / (repair['old_file']['sha256'] + '.lean')
                write_new(history, previous)
                delta = json.loads(checked_file(repair['delta']['path'], repair['delta']))
                rewritten = previous.decode('utf-8')
                for change in delta['replacements']:
                    assert rewritten.count(change['before']) == change['count']
                    rewritten = rewritten.replace(change['before'], change['after'])
                assert rewritten.encode('utf-8') == source
                temporary = destination.with_name(destination.name + '.source02.tmp')
                write_new(temporary, source)
                temporary.replace(destination)
                record['unaccepted_source_replacement'] = {
                    'module': name, 'old_file': repair['old_file'], 'new_file': repair['new_file'],
                    'old_source_preserved': str(history), 'accepted_pair_changed': False}
            else:
                write_new(destination, source)
        actual = {p.relative_to(payload).as_posix() for p in payload.rglob('*') if p.is_file()}
        assert actual == set(c['files']) and len(actual) == 475
        record.update(status='passed', method='EXACT_ACCEPTED_OBJECT_COPY_ONLY',
            retained_baseline_source_object_pairs=145, retained_baseline_input_files=472,
            retained_accepted_target_modules=SELECTED,
            baseline_target_compiled_by_this_stage=False,
            baseline_accepted_source_objects_retained=True, failed_unaccepted_source_never_accepted=True,
            source_object_pairs=146, input_files=475,
            reachable_project_imports=c['target_reachable_project_dependency_count'],
            pairs=[row[3] for row in rows], new_target_order=c['target_order'],
            original_baseline_recovery_sha256=file_sha(out / 'accepted-gap-low-one-recovery.json'))
    except BaseException as error:
        record.update(status='failed', error=repr(error))
        raise
    finally:
        save()
    check_files(c, out, portable, recent, stationary, file_sha)
    return payload, base_zip, delta_zip

def check_files(c, out, portable, recent, stationary, file_sha):
    old = baseline(c)
    previous_helper(c)['check_files'](old, out, portable, recent, stationary, file_sha)
    spec = c['accepted_literal']
    root = Path(*relative(spec['public_root']).parts)
    evidence = out / 'accepted-gap-collector-evidence'
    for member, pin in spec['files'].items():
        checked_file(root.joinpath(*relative(member).parts), pin)
        copied = evidence.joinpath(*relative(member).parts)
        assert copied.is_file() and not copied.is_symlink()
        data = copied.read_bytes()
        assert len(data) == pin['bytes'] and digest(data) == pin['sha256']

    repair = spec['failed_source_replacement']
    original = out / 'unaccepted-source-history' / (repair['old_file']['sha256'] + '.lean')
    assert original.is_file() and not original.is_symlink()
    assert original.stat().st_size == repair['old_file']['bytes']
    assert file_sha(original) == repair['old_file']['sha256']
