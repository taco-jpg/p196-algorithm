#!/usr/bin/env python3
"""Copy one accepted Init-only StationaryTripleCycle pair; no old proof calls."""
from pathlib import Path, PurePosixPath
import hashlib, json, stat, zipfile

MODULE = 'P196.UniformSixRelaxationProbe.StationaryTripleCycle'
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
    path = Path(path); assert not path.exists()
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream: stream.write(data)
    path.chmod(0o444)

def baseline(c):
    spec = c['accepted_stationary']
    old = json.loads(checked_file(spec['baseline_pins']['path'], spec['baseline_pins']))
    assert len(old['modules']) == 134 and len(old['files']) == 448
    base_master = json.loads(checked_file(spec['baseline_master']['path'], spec['baseline_master']))
    assert base_master['status'] == 'passed' and base_master['modules'] == old['modules']
    assert base_master['source_commit'] == spec['baseline_source_commit']
    assert base_master['manifest_sha256'] == spec['baseline_pins']['sha256']
    assert base_master['all_input_bytes_unchanged'] and base_master['strict_objects_and_replayed_objects_identical']
    for key in ('base', 'delta', 'artifact_recovery', 'restored_files',
                'accepted_portable', 'accepted_local_pairs', 'accepted_six'):
        assert c[key] == old[key], ('Original transport changed', key)
    for name, row in old['modules'].items():
        assert c['modules'][name] == row, ('Original134 pair changed', name)
    for member, row in old['files'].items():
        assert c['files'][member] == row, ('Original448 input changed', member)
    for member, row in old['new_sources'].items():
        assert c['new_sources'][member] == row
    assert set(c['modules']) - set(old['modules']) == {MODULE}
    assert len(c['modules']) == 135 and len(c['targets']) == 1
    expected = dict(old['files'])
    extra = c['modules'][MODULE]
    for key in ('source', 'object'):
        assert extra[key] not in expected
        expected[extra[key]] = c['files'][extra[key]]
    for row in c['targets'].values():
        assert row['source'] not in expected
        expected[row['source']] = c['files'][row['source']]
    assert c['files'] == expected and len(expected) == 451
    return old

def verified_material(c, audit_axioms):
    spec = c['accepted_stationary']; old = baseline(c)
    root = Path(*relative(spec['public_root']).parts)
    blobs = {name: checked_file(root.joinpath(*relative(name).parts), pin)
             for name, pin in spec['files'].items()}
    pins = json.loads(blobs['source_pins.json'])
    master = json.loads(blobs['strict-object-verification.json'])
    target = json.loads(blobs['target-0.json'])
    receipt_manifest = json.loads(blobs['receipt_manifest.json'])
    row = c['modules'][MODULE]
    assert master['status'] == target['status'] == 'passed'
    assert target['stage'] == 'complete' and target == master['targets'][MODULE]
    assert master['source_commit'] == spec['source_commit']
    assert master['manifest_sha256'] == digest(blobs['source_pins.json'])
    assert master['compiler_sha256'] == c['expected_compiler_sha256']
    assert master['checker_sha256'] == c['expected_checker_sha256']
    assert master['checker_commit'] == c['checker_source_commit']
    assert master['all_input_bytes_unchanged'] and master['strict_objects_and_replayed_objects_identical']
    assert master['dependency_compilation'] is False and master['dependency_replays_repeated'] is False
    assert target['module'] == MODULE
    assert target['source_sha256'] == row['source_sha256']
    assert target['object_sha256'] == row['object_sha256']
    assert all(target[k] is True for k in ('source_unchanged', 'object_unchanged',
        'object_unchanged_after_replay', 'strict_object_and_replayed_object_identical'))
    assert len(pins['modules']) == 128 and master['modules'] == pins['modules']
    for name, binding in pins['modules'].items():
        assert old['modules'][name] == binding, ('Original accepted context changed', name)
    previous = pins['targets'][MODULE]
    for key in ('source', 'source_sha256', 'object', 'imports'):
        assert previous[key] == row[key]
    assert not any(x.startswith('P196.') for x in row['imports'])
    source = blobs['StationaryTripleCycle.lean']
    assert digest(source) == row['source_sha256']
    assert target['endpoints'] == previous['endpoints']
    assert receipt_manifest['status'] == 'passed'
    assert receipt_manifest['source_commit'] == spec['source_commit']
    for name, sha in receipt_manifest['sha256'].items():
        assert name in blobs and digest(blobs[name]) == sha
    for kind in ('build', 'replay', 'endpoint_audit'):
        action = target[kind]
        assert action['status'] == 'passed' and action['exit_code'] == 0 and not action['wall_timeout']
        assert action['LEAN_NUM_THREADS'] == '1'
        assert digest(blobs[action['name'] + '.log']) == action['log_sha256']
    assert target['build']['command'][1:3] == ['-j1', '-DwarningAsError=true']
    assert target['build']['command'][-2:] == [target['object'], target['source']]
    assert target['replay']['command'][-1] == MODULE
    assert digest(blobs['AuditTarget0.lean']) == target['audit_source_sha256']
    expected_audit = 'import ' + MODULE + '\n' + ''.join(
        '#print axioms ' + name + '\n' for name in target['endpoints'])
    assert blobs['AuditTarget0.lean'] == expected_audit.encode()
    assert audit_axioms(blobs['strict-build-0.log'].decode(), target['endpoints']) == target['build_axioms']
    assert audit_axioms(blobs['audit-imported-endpoints-0.log'].decode(), target['endpoints']) == target['axioms']
    assert target['axioms'] == target['build_axioms']
    return old, blobs, row, target

def read_member(archive, member, limit, expected_sha, expected_bytes=None):
    relative(member)
    info = archive.getinfo(member)
    assert not info.is_dir() and not (info.flag_bits & 1)
    assert not stat.S_ISLNK(info.external_attr >> 16)
    assert 0 <= info.file_size <= limit
    with archive.open(info) as stream:
        data = stream.read(limit + 1)
        assert len(data) <= limit and not stream.read(1)
    assert len(data) == info.file_size and digest(data) == expected_sha
    assert expected_bytes is None or len(data) == expected_bytes
    return data

def stage(c, out, portable, recent, original_stage, download, file_sha, audit_axioms):
    old, blobs, row, target = verified_material(c, audit_axioms)
    payload, base_zip, delta_zip = recent['stage'](old, out, portable, original_stage, audit_axioms)
    spec = c['accepted_stationary']
    transport = out.parent / (out.name + '-transport')
    transport.mkdir(parents=True, exist_ok=True)
    archive_path = transport / ('stationary-' + str(spec['artifact']['artifact_id']) + '.zip')
    record_path = out / 'accepted-stationary-recovery.json'
    record = {'status': 'running', 'module': MODULE,
        'dependency_compiler_calls': 0, 'dependency_replay_calls': 0,
        'old_receipts_rewritten': False, 'original_process_paths_changed': False}
    def save(): record_path.write_text(json.dumps(record, indent=2) + '\n')
    save()
    try:
        download(spec['artifact'], archive_path)
        evidence = out / 'accepted-stationary-evidence'
        for name, data in blobs.items():
            write_new(evidence.joinpath(*relative(name).parts), data)
        with zipfile.ZipFile(archive_path) as archive:
            names = archive.namelist()
            assert len(names) == len(set(names)), 'Duplicate accepted artifact member'
            for member in spec['archive_evidence']:
                expected = blobs[member]
                actual = read_member(archive, member, 2 * 1024 * 1024,
                                     digest(expected), len(expected))
                assert actual == expected
            source = read_member(archive, 'payload/' + row['source'],
                1024 * 1024, row['source_sha256'], len(blobs['StationaryTripleCycle.lean']))
            assert source == blobs['StationaryTripleCycle.lean']
            obj = read_member(archive, 'payload/' + row['object'],
                              MAX_OBJECT, row['object_sha256'])
        write_new(payload / row['source'], source)
        write_new(payload / row['object'], obj)
        for name in c['target_order']:
            binding = c['targets'][name]
            new = c['new_sources'][binding['source']]
            assert new['sha256'] == binding['source_sha256']
            assert new['public_source_path'] == binding['public_source_path']
            data = checked_file(binding['public_source_path'], new)
            write_new(payload.joinpath(*relative(binding['source']).parts), data)
        actual_files = {p.relative_to(payload).as_posix() for p in payload.rglob('*') if p.is_file()}
        assert actual_files == set(c['files']) and len(actual_files) == 451
        record.update(status='passed', method='COPY_ONLY_EXACT_ACCEPTED_STATIONARY_PAIR',
            original_source_commit=spec['source_commit'],
            original_receipt_commit=spec['receipt_commit'],
            source_sha256=digest(source), source_bytes=len(source),
            object_sha256=digest(obj), object_bytes=len(obj),
            original_object_bytes_previously_recorded=None,
            original_master_sha256=digest(blobs['strict-object-verification.json']),
            original_target_sha256=digest(blobs['target-0.json']),
            original_context_pairs_preserved=128, full_context_pairs=135,
            reachable_project_imports=118, input_file_count=451,
            archive_sha256=file_sha(archive_path), archive_bytes=archive_path.stat().st_size,
            actual_project_imports=[], explicit_installed_imports=row['imports'])
    except BaseException as error:
        record.update(status='failed', error=repr(error))
        if archive_path.exists():
            record.update(retained_archive_bytes=archive_path.stat().st_size,
                          retained_archive_sha256=file_sha(archive_path))
        raise
    finally: save()
    check_files(c, out, portable, recent, file_sha)
    return payload, base_zip, delta_zip

def check_files(c, out, portable, recent, file_sha):
    old = baseline(c)
    recent['check_files'](old, out, portable)
    spec = c['accepted_stationary']
    root = Path(*relative(spec['public_root']).parts)
    evidence = out / 'accepted-stationary-evidence'
    for member, pin in spec['files'].items():
        checked_file(root.joinpath(*relative(member).parts), pin)
        copied = evidence.joinpath(*relative(member).parts)
        assert copied.is_file() and not copied.is_symlink()
        data = copied.read_bytes()
        assert len(data) == pin['bytes'] and digest(data) == pin['sha256']
    archive_path = out.parent / (out.name + '-transport') / (
        'stationary-' + str(spec['artifact']['artifact_id']) + '.zip')
    assert archive_path.stat().st_size == spec['artifact']['zip_bytes']
    assert file_sha(archive_path) == spec['artifact']['zip_sha256']
