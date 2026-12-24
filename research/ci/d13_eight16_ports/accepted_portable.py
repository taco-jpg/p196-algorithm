"""Copy exact accepted objects and verify their original evidence; execute no proof."""
from pathlib import Path, PurePosixPath
import base64, copy, gzip, hashlib, io, json
digest = lambda data: hashlib.sha256(data).hexdigest()

def checked_file(c, member):
    spec = c['accepted_portable']; rel = PurePosixPath(member)
    assert not rel.is_absolute() and '..' not in rel.parts
    root = Path(spec['public_root'])
    assert not root.is_absolute() and '..' not in root.parts
    path = root.joinpath(*rel.parts)
    assert path.is_file() and not path.is_symlink()
    assert Path.cwd().resolve() in path.resolve().parents
    data = path.read_bytes(); binding = spec['files'][member]
    assert len(data) == binding['bytes'] and digest(data) == binding['sha256'], member
    return data

def write_new(path, data):
    path = Path(path); assert not path.exists() and not path.is_symlink()
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream: stream.write(data)
    path.chmod(0o444)

def base_projection(c):
    p = copy.deepcopy(c); spec = c['accepted_portable']
    assert len(c['modules']) == 132 and len(spec['selected']) == 2
    assert len(c['targets']) == len(c['target_order']) == 2
    first, second = c['target_order']
    for name in spec['selected']:
        binding = p['modules'].pop(name)
        for kind in ('source', 'object'): del p['files'][binding[kind]]
    second_source = p['targets'].pop(second)['source']
    del p['files'][second_source]; del p['new_sources'][second_source]
    p['target_order'] = [first]; p['verified_dependency_count'] = 130
    assert len(p['modules']) == 130 and len(p['files']) == 439
    assert len(p['new_sources']) == len(p['targets']) == 1
    return p

def verified_material(c, audit_axioms):
    spec = c['accepted_portable']
    blobs = {name: checked_file(c, name) for name in spec['files']}
    manifest = json.loads(blobs[spec['manifest']])
    assert manifest['status'] == 'BYTES_PRESERVED_FROM_EXPLICIT_ACCEPTED_RECEIPTS'
    assert manifest['original_gate_status'] == 'passed'
    assert manifest['compiler_or_replay_invoked'] is False
    assert manifest['new_mathematical_credit'] is False
    for member, binding in manifest['files'].items():
        if member in blobs:
            assert spec['files'][member]['sha256'] == binding['sha256']
            assert spec['files'][member]['bytes'] == binding['bytes']
    pins = json.loads(blobs[spec['source_pins']]); master = json.loads(blobs[spec['master']])
    assert digest(blobs[spec['source_pins']]) == manifest['source_pins_sha256']
    assert digest(blobs[spec['master']]) == manifest['original_master_sha256']
    assert master['status'] == 'passed' and master['all_input_bytes_unchanged']
    assert master['all_cache_objects_exactly_recovered'] is True
    assert master['manifest_sha256'] == manifest['source_pins_sha256']
    assert master['modules'] == pins['modules']
    assert len(pins['modules']) == len(c['modules']) == 132
    for name, binding in c['modules'].items():
        for key in ('source_sha256', 'object_sha256', 'imports'):
            assert pins['modules'][name][key] == binding[key], ('Accepted context changed', name, key)
    assert master['compiler_sha256'] == c['expected_compiler_sha256']
    assert master['checker_sha256'] == c['expected_checker_sha256']
    assert master['checker_commit'] == c['checker_source_commit']
    rows = []
    for name in spec['selected']:
        pub = manifest['published'][name]; b = c['modules'][name]; old = spec['pairs'][name]
        assert pub['module'] == name and pub['kind'] == 'exact_accepted_object_recovered_original_replay_reused'
        assert pub['selector'] == ['cache_reconstruction', name]
        assert pub['source_sha256'] == b['source_sha256']
        assert pub['object_sha256'] == pub['roundtrip_sha256'] == b['object_sha256']
        assert pub['roundtrip_bytes'] == pub['object_bytes'] <= manifest['object_limit_bytes'] == 33554432
        source = blobs[pub['source_file']]
        assert digest(source) == b['source_sha256'] and len(source) == pub['source_bytes']
        encoded = blobs[pub['encoded_object_file']]
        assert digest(encoded) == pub['base64_sha256'] and len(encoded) == pub['base64_bytes']
        compressed = base64.b64decode(b''.join(encoded.splitlines()), validate=True)
        assert digest(compressed) == pub['gzip_sha256'] and len(compressed) == pub['gzip_bytes']
        assert compressed[4:8] == b'\0' * 4 and pub['encoding'] == 'gzip-mtime0-base64-lines'
        with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode='rb') as stream:
            obj = stream.read(pub['object_bytes'] + 1)
        assert len(obj) == pub['object_bytes'] and digest(obj) == b['object_sha256']
        for kind, data in (('source', source), ('object', obj)):
            expected = c['files'][b[kind]]
            assert len(data) == expected['bytes'] and digest(data) == expected['sha256']
        pair = json.loads(blobs[old['paired']]); audit = json.loads(blobs[old['audit']])
        registry = json.loads(blobs[old['registry']])
        assert registry['module'] == name
        assert registry['status'] in ('STRICT_BUILD_OFFICIAL_REPLAY_AXIOM_AUDIT_PASS', 'STRICT_BUILD_SAME_OBJECT_OFFICIAL_REPLAY_IMPORTED_AXIOM_AUDIT_PASS')
        assert registry['source_sha256'] == b['source_sha256']
        assert registry['object_sha256'] == b['object_sha256']
        if 'dependency_manifest_sha256' in registry:
            dep_bytes = blobs[old['dependency_manifest']]
            assert digest(dep_bytes) == registry['dependency_manifest_sha256']
            deps = json.loads(dep_bytes)['modules']
            assert len(deps) == registry['dependency_count'] == 74
            for dependency, previous in deps.items():
                for key in ('source_sha256', 'object_sha256', 'imports'):
                    assert c['modules'][dependency][key] == previous[key]
        else:
            assert registry['project_dependencies'] == []
        assert registry.get('paired_receipt_sha256', registry.get('verification_receipt_sha256')) == digest(blobs[old['paired']])
        assert [a['action'] for a in pair] == ['build', 'replay']
        for action in pair:
            assert action['module'] == name and action['status'] == 'PASS' and action['exit_code'] == 0
            assert action['source_unchanged'] and action['source_sha256'] == b['source_sha256']
            assert action['olean_sha256'] == b['object_sha256']
        assert '-j1' in pair[0]['args'] and '-DwarningAsError=true' in pair[0]['args']
        assert pair[1]['args'][-1] == name
        assert audit['exit_code'] == 0 and audit.get('status') in (None, 'PASS')
        assert audit['object_sha256'] == b['object_sha256']
        if 'source_sha256' in audit: assert audit['source_sha256'] == b['source_sha256']
        audit_binding = registry.get('endpoint_audit')
        expected_audit = audit_binding['sha256'] if audit_binding else registry['imported_axiom_receipt_sha256']
        assert digest(blobs[old['audit']]) == expected_audit
        log_hash = audit['log']['sha256'] if isinstance(audit['log'], dict) else audit['log_sha256']
        assert digest(blobs[old['audit_log']]) == log_hash
        endpoints = registry.get('endpoint_names', registry.get('endpoints'))
        assert audit_axioms(blobs[old['audit_log']].decode(), endpoints) == registry['axioms'] == pub['axioms']
        recovered = master['cache_reconstruction'][name]
        assert json.loads(blobs[old['cache_record']]) == recovered
        assert recovered['status'] == 'EXACT_ACCEPTED_OBJECT_RECONSTRUCTED_PRIOR_REPLAY_REUSED'
        assert recovered['source_sha256'] == b['source_sha256']
        assert recovered['actual_object_sha256'] == recovered['expected_object_sha256'] == b['object_sha256']
        assert recovered['actual_object_bytes'] == recovered['expected_object_bytes'] == len(obj)
        assert recovered['source_unchanged'] and recovered['exact_accepted_object_identity']
        assert recovered['fresh_official_replay'] is False and recovered['repeated_official_replay'] is False
        identity = recovered['original_replay_identity']
        assert identity == pub['original_replay_identity']
        assert identity['document_sha256'] == digest(blobs[old['paired']])
        assert identity['json_selector'] == [1] and identity['action'] == pair[1]['action'] == 'replay'
        assert identity['original_exit_code'] == pair[1]['exit_code'] == 0
        assert identity['module'] == name and identity['source_sha256'] == b['source_sha256']
        assert identity['object_sha256'] == b['object_sha256'] and identity['new_official_replay'] is False
        assert recovered['printed_axioms'] == registry['axioms']
        build = recovered['strict_build']
        assert build['status'] == 'passed' and build['exit_code'] == 0 and not build['wall_timeout']
        assert digest(blobs[old['cache_log']]) == build['log_sha256']
        assert audit_axioms(blobs[old['cache_log']].decode(), endpoints) == registry['axioms']
        rows.append((name, source, obj, {'module': name, 'source_sha256': b['source_sha256'],
            'object_sha256': b['object_sha256'], 'object_bytes': len(obj),
            'original_pair_sha256': digest(blobs[old['paired']]),
            'original_audit_sha256': digest(blobs[old['audit']]),
            'accepted_context_pins_sha256': digest(blobs[spec['source_pins']]),
            'accepted_context_master_sha256': digest(blobs[spec['master']]),
            'original_replay_selector': identity, 'new_compilation': False, 'new_replay': False}))
    return rows, blobs

def stage(c, out, original_stage, audit_axioms):
    spec = c['accepted_portable']
    assert spec['selected'] == ['P196.UniformSixRelaxationProbe.SharedThird',
                                'P196.UniformSixRelaxationProbe.OddExtremalTurn']
    rows, blobs = verified_material(c, audit_axioms)
    payload, base_zip, delta_zip = original_stage(base_projection(c), out)
    evidence = out / 'portable-accepted-evidence'
    for member, data in blobs.items(): write_new(evidence / member, data)
    for name, source, obj, _ in rows:
        binding = c['modules'][name]
        write_new(payload / binding['source'], source)
        write_new(payload / binding['object'], obj)
    second = c['target_order'][1]; b = c['targets'][second]
    source_member = b['source']; new = c['new_sources'][source_member]
    rel = PurePosixPath(source_member)
    public = PurePosixPath(b['public_source_path'])
    assert not rel.is_absolute() and '..' not in rel.parts
    assert not public.is_absolute() and '..' not in public.parts
    assert new['public_source_path'] == str(public)
    source = Path(*public.parts)
    assert source.is_file() and not source.is_symlink()
    assert Path.cwd().resolve() in source.resolve().parents
    data = source.read_bytes()
    assert digest(data) == b['source_sha256'] == new['sha256']
    assert len(data) == new['bytes']
    write_new(payload / source_member, data)
    actual_files = {p.relative_to(payload).as_posix() for p in payload.rglob('*') if p.is_file()}
    assert actual_files == set(c['files']) and len(actual_files) == 444
    result = {'status': 'passed', 'method': 'Copy exact permanently published objects; no reconstruction compiler',
        'pairs': [row[3] for row in rows], 'total_verified_pairs': 132,
        'source_and_input_files': 444, 'sequential_new_targets': c['target_order'],
        'unchanged_stage_payload_used_for_130_pair_first_source_projection': True,
        'old_compiler_calls': 0, 'old_checker_calls': 0,
        'original_receipts_rewritten': False, 'original_process_paths_changed': False,
        'public_files': spec['files'],
        'original_shared_audit_log_recovery': 'Exact historical byte digest matched; no new audit executed.'}
    (out / 'portable-pair-recovery.json').write_text(json.dumps(result, indent=2) + '\n')
    check_files(c, out)
    return payload, base_zip, delta_zip

def check_files(c, out):
    for member in c['accepted_portable']['files']:
        original = checked_file(c, member)
        copied = out / 'portable-accepted-evidence' / member
        assert copied.is_file() and not copied.is_symlink()
        assert copied.read_bytes() == original
