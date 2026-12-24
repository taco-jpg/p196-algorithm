#!/usr/bin/env python3
"""Copy two already accepted six-row pairs into the unchanged132-pair root."""
from pathlib import Path, PurePosixPath
import base64, gzip, hashlib, io, json

SELECTED = [
    'P196.UniformSixRelaxationProbe.SharedPredecessorSix',
    'P196.UniformSixRelaxationProbe.EvenSixRowHiddenTurn',
]
MAX_OBJECT = 32 * 1024 * 1024

def digest(data): return hashlib.sha256(data).hexdigest()

def relative(member):
    p = PurePosixPath(member)
    assert member and not p.is_absolute() and '..' not in p.parts and '\\' not in member
    return p

def checked_file(path, binding):
    path = Path(path)
    assert path.is_file() and not path.is_symlink()
    assert Path.cwd().resolve() in path.resolve().parents
    data = path.read_bytes()
    assert len(data) == binding['bytes'] and digest(data) == binding['sha256']
    return data

def write_new(path, data):
    path = Path(path)
    assert not path.exists()
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream: stream.write(data)
    path.chmod(0o444)

def baseline(c):
    spec = c['accepted_six']
    old = json.loads(checked_file(spec['baseline_source_pins']['path'],
                                  spec['baseline_source_pins']))
    assert len(old['modules']) == 132 and len(old['files']) == 444
    assert old['target_order'] == SELECTED
    for key in ('base', 'delta', 'artifact_recovery', 'restored_files',
                'accepted_portable', 'accepted_local_pairs'):
        assert c[key] == old[key], ('Original transport changed', key)
    for name, binding in old['modules'].items():
        assert c['modules'][name] == binding, ('Original132 binding changed', name)
    for member, binding in old['files'].items():
        assert c['files'][member] == binding, ('Original444 file changed', member)
    assert set(c['modules']) - set(old['modules']) == set(SELECTED)
    assert len(c['modules']) == 134 and len(c['targets']) == 2
    expected = dict(old['files'])
    for name in SELECTED:
        row = c['modules'][name]
        assert row['object'] not in expected
        expected[row['object']] = c['files'][row['object']]
    for row in c['targets'].values():
        assert row['source'] not in expected
        expected[row['source']] = c['files'][row['source']]
    assert c['files'] == expected and len(expected) == 448
    return old

def verified_material(c, audit_axioms):
    spec = c['accepted_six']; old = baseline(c)
    root = Path(*relative(spec['public_root']).parts)
    blobs = {name: checked_file(root.joinpath(*relative(name).parts), pin)
             for name, pin in spec['files'].items()}
    manifest = json.loads(blobs['manifest.json'])
    assert manifest['status'] == 'BYTES_PRESERVED_FROM_EXPLICIT_ACCEPTED_RECEIPTS'
    assert manifest['selected'] == SELECTED and set(manifest['published']) == set(SELECTED)
    assert manifest['not_published'] == {} and manifest['original_gate_status'] == 'passed'
    assert manifest['compiler_or_replay_invoked'] is False
    assert manifest['source_commit'] == spec['source_commit']
    assert manifest['source_pins_sha256'] == spec['baseline_source_pins']['sha256']
    assert manifest['original_master_sha256'] == spec['master_sha256']
    assert manifest['publication_helper_sha256'] == 'bbc69e609a9b98519cda5af1b029ab442c354934fc5405326d55a2ffef72c7f2'
    assert set(spec['files']) == set(manifest['files']) | {'manifest.json'}
    for name, pin in manifest['files'].items():
        assert {k: spec['files'][name][k] for k in ('sha256', 'bytes')} == pin
    def by_hash(value):
        name = 'evidence/' + value + '.raw'
        assert name in blobs and digest(blobs[name]) == value
        return blobs[name]
    raw_pins = by_hash(manifest['source_pins_sha256'])
    assert raw_pins == checked_file(spec['baseline_source_pins']['path'],
                                    spec['baseline_source_pins'])
    master = json.loads(by_hash(spec['master_sha256']))
    assert master['status'] == 'passed' and master['completed_utc']
    assert master['source_commit'] == spec['source_commit']
    assert master['manifest_sha256'] == spec['baseline_source_pins']['sha256']
    assert master['modules'] == old['modules'] and master['target_source_bindings'] == old['targets']
    assert master['completed_targets'] == SELECTED
    assert master['compiler_sha256'] == c['expected_compiler_sha256']
    assert master['checker_sha256'] == c['expected_checker_sha256']
    assert master['checker_commit'] == c['checker_source_commit']
    assert master['all_input_bytes_unchanged'] and master['strict_objects_and_replayed_objects_identical']
    path_evidence = {r['original_path']: r for r in manifest['raw_evidence']}
    result = []
    for name in SELECTED:
        published = manifest['published'][name]
        assert published == json.loads(blobs['objects/' + name + '.json'])
        assert published['kind'] == 'new_target_already_verified'
        assert published['module'] == name and published['selector'] == ['targets', name]
        raw = master['targets'][name]
        assert raw == json.loads(by_hash(spec['target_receipt_sha256'][name]))
        assert raw['module'] == name and raw['status'] == 'passed' and raw['stage'] == 'complete'
        assert raw['source_unchanged'] and raw['object_unchanged'] and raw['object_unchanged_after_replay']
        assert raw['strict_object_and_replayed_object_identical']
        binding = c['modules'][name]; original = old['targets'][name]
        for key in ('source', 'source_sha256', 'object', 'imports'):
            assert binding[key] == original[key]
        assert binding['new_compilation'] is False
        assert binding['object_sha256'] == raw['object_sha256'] == published['object_sha256']
        assert binding['source_sha256'] == raw['source_sha256'] == published['source_sha256']
        assert raw['source'] == published['original_source_path']
        assert raw['object'] == published['original_object_path']
        assert raw['endpoints'] == original['endpoints']
        assert raw['axioms'] == raw['build_axioms'] == published['axioms']
        for kind in ('build', 'replay', 'endpoint_audit'):
            action = raw[kind]
            assert action['status'] == 'passed' and action['exit_code'] == 0 and not action['wall_timeout']
            assert action['LEAN_PATH'] == master['LEAN_PATH']
            assert action['LEAN_NUM_THREADS'] == '1'
            item = path_evidence[action['log']]
            assert item['sha256'] == action['log_sha256']
            assert len(by_hash(item['sha256'])) == item['bytes']
        assert '-j1' in raw['build']['command'] and '-DwarningAsError=true' in raw['build']['command']
        assert raw['build']['command'][0] == master['compiler']
        assert raw['build']['command'][-2:] == [raw['object'], raw['source']]
        assert raw['replay']['command'] == [master['checker'], name]
        assert raw['endpoint_audit']['command'][0] == master['compiler']
        assert '-DwarningAsError=true' in raw['endpoint_audit']['command']
        for kind in ('build', 'endpoint_audit'):
            assert audit_axioms(by_hash(raw[kind]['log_sha256']).decode('utf-8'),
                                raw['endpoints']) == raw['axioms']
        audit_path = raw['endpoint_audit']['command'][-1]
        audit_bytes = by_hash(raw['audit_source_sha256'])
        assert path_evidence[audit_path]['sha256'] == raw['audit_source_sha256']
        expected_audit = ('import ' + name + '\n' +
                          ''.join('#print axioms ' + e + '\n' for e in raw['endpoints']))
        assert audit_bytes.decode('utf-8') == expected_audit
        source = blobs[published['source_file']]
        assert len(source) == published['source_bytes'] and digest(source) == binding['source_sha256']
        encoded = blobs[published['encoded_object_file']]
        assert len(encoded) == published['base64_bytes'] and digest(encoded) == published['base64_sha256']
        compressed = base64.b64decode(b''.join(encoded.split()), validate=True)
        assert len(compressed) == published['gzip_bytes'] and digest(compressed) == published['gzip_sha256']
        assert published['encoding'] == 'gzip-mtime0-base64-lines'
        assert compressed[:2] == b'\x1f\x8b' and compressed[4:8] == b'\0\0\0\0'
        assert 0 < published['object_bytes'] <= MAX_OBJECT
        with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode='rb') as stream:
            obj = stream.read(MAX_OBJECT + 1)
            assert stream.read(1) == b''
        assert len(obj) == published['object_bytes'] == published['roundtrip_bytes']
        assert digest(obj) == binding['object_sha256'] == published['roundtrip_sha256']
        assert c['files'][binding['object']] == {'sha256': digest(obj), 'bytes': len(obj)}
        result.append((name, source, obj, {'module': name,
            'source_sha256': binding['source_sha256'], 'object_sha256': binding['object_sha256'],
            'object_bytes': len(obj), 'original_source_path': raw['source'],
            'original_object_path': raw['object'], 'master_sha256': spec['master_sha256'],
            'target_receipt_sha256': spec['target_receipt_sha256'][name],
            'original_compile_replay_audit_exits': [0, 0, 0],
            'new_compile_replay_invocations': 0}))
    return old, blobs, result

def stage(c, out, old_helper, original_stage, audit_axioms):
    old, blobs, rows = verified_material(c, audit_axioms)
    payload, base_zip, delta_zip = old_helper['stage'](old, out, original_stage, audit_axioms)
    evidence = out / 'accepted-six-evidence'
    for name, data in blobs.items():
        write_new(evidence.joinpath(*relative(name).parts), data)
    for name, source, obj, _ in rows:
        binding = c['modules'][name]
        existing = payload / binding['source']
        assert existing.is_file() and not existing.is_symlink()
        assert existing.read_bytes() == source
        write_new(payload / binding['object'], obj)
    for name in c['target_order']:
        binding = c['targets'][name]
        new = c['new_sources'][binding['source']]
        assert new['sha256'] == binding['source_sha256']
        assert new['public_source_path'] == binding['public_source_path']
        data = checked_file(binding['public_source_path'], new)
        write_new(payload.joinpath(*relative(binding['source']).parts), data)
    actual_files = {p.relative_to(payload).as_posix() for p in payload.rglob('*') if p.is_file()}
    assert actual_files == set(c['files']) and len(actual_files) == 448
    record = {'status': 'passed', 'method': 'Exact accepted-object decoding and copy only',
              'original132_pairs_unchanged': True, 'original444_files_unchanged': True,
              'total_verified_pairs': 134, 'source_and_input_files': 448,
              'pairs': [row[3] for row in rows], 'new_target_order': c['target_order'],
              'original_receipts_rewritten': False, 'original_process_paths_changed': False,
              'old_compiler_calls': 0, 'old_checker_calls': 0,
              'public_files': c['accepted_six']['files'],
              'original_source_commit': c['accepted_six']['source_commit'],
              'original_receipt_commit': c['accepted_six']['receipt_commit']}
    (out / 'accepted-six-recovery.json').write_text(json.dumps(record, indent=2) + '\n')
    check_files(c, out, old_helper)
    return payload, base_zip, delta_zip

def check_files(c, out, old_helper):
    old = baseline(c)
    old_helper['check_files'](old, out)
    spec = c['accepted_six']; root = Path(*relative(spec['public_root']).parts)
    evidence = out / 'accepted-six-evidence'
    for member, binding in spec['files'].items():
        checked_file(root.joinpath(*relative(member).parts), binding)
        copied = evidence.joinpath(*relative(member).parts)
        assert copied.is_file() and not copied.is_symlink()
        data = copied.read_bytes()
        assert len(data) == binding['bytes'] and digest(data) == binding['sha256']
