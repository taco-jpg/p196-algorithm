#!/usr/bin/env python3
"""Copy-only251: exact accepted250 restoration plus the original accepted NineInterval pair."""
from pathlib import Path, PurePosixPath
import base64, copy, gzip, hashlib, io, json, re, runpy

CONTEXT_SHA = '619728b6e498a903b2389a15891d37d5964ab798cdda66b6cba3cae3b87634d3'
BASE250_SHA = '5d7d6723095caf2ce430d492a6ec9f9cb5bd7ce2ff768cb4848f3dc9af469522'
BASE_HELPER_SHA = 'ff71db41e6cc90a9921549f65655031b7d9d91e079cd99fc63c3dcb90c3569aa'
GROUP_SHA = '4ea876ddba87f6de7027729f36ff4921794794706536e781152d7112e2e20e8b'
OLD = 'P196.UniformSixRelaxationProbe.EvenNineIntervalTurn'
NEW = 'P196.UniformSixRelaxationProbe.NormalizedEvenNineIntervalTurn'
ORIGINAL_SOURCE = 'c271a7e966a486131c1f7939002ea79be981025c'
ORIGINAL_RECEIPT = '348579ef6500c3fbc5f3a56820a1d4c814374ff8'
COPY_SOURCE = 'fce9204ec61a9ae5e56f9ffc06e2169ea51e3f74'
COPY_RECEIPT = 'ab74466f5293a36ffadf17f386f0cfd7bd45314a'
OBJECT_LIMIT = 32 * 1024**2

def digest(data):
    return hashlib.sha256(data).hexdigest()

def safe(name):
    p = PurePosixPath(name)
    assert name and '\\' not in name and not p.is_absolute() and '..' not in p.parts
    assert p.as_posix() == name
    return p

def printed_axioms(data):
    text = data.decode('utf-8')
    assert 'sorryAx' not in text
    found = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        assert name not in found
        found[name] = [x.strip() for x in body.split(',') if x.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        assert name not in found
        found[name] = []
    return found

def restore(c, repo, out, download_pinned_artifact, sha):
    watched = {}
    def read(pin):
        rel = safe(pin['path']); path = repo / rel.as_posix()
        assert c['public_files'][pin['path']] == {'sha256': pin['sha256'], 'bytes': pin['bytes']}
        assert path.is_file() and not path.is_symlink()
        data = path.read_bytes()
        assert len(data) <= OBJECT_LIMIT
        assert len(data) == pin['bytes'] and digest(data) == pin['sha256']
        watched[path] = (pin['sha256'], pin['bytes'])
        return data

    context_raw = read(c['accepted_context'])
    base_raw = read(c['base250_context'])
    group_raw = read(c['original_nine_interval_group'])
    helper_raw = read(c['base250_restoration_helper'])
    assert digest(context_raw) == CONTEXT_SHA
    assert digest(base_raw) == BASE250_SHA
    assert digest(group_raw) == GROUP_SHA
    assert digest(helper_raw) == BASE_HELPER_SHA
    ctx, base, group = json.loads(context_raw), json.loads(base_raw), json.loads(group_raw)
    assert c['modules'] == ctx['modules'] and len(ctx['modules']) == 251
    assert len(ctx['files']) == 682
    assert len(base['modules']) == 250 and len(base['files']) == 680
    assert set(ctx['modules']) == set(base['modules']) | {OLD}
    assert OLD not in base['modules'] and NEW not in ctx['modules']
    assert c['target_order'] == [NEW] and set(c['targets']) == {NEW}
    assert group['module'] == OLD and group['kind'] == 'hosted_original_artifact_copy'
    assert group['selected_context']['sha256'] == CONTEXT_SHA
    assert group['basis_context250']['sha256'] == BASE250_SHA
    row = ctx['modules'][OLD]
    assert row == group['row'] and row['new_compilation'] is False
    for name, old in base['modules'].items():
        assert ctx['modules'][name] == old
    for name, pin in base['files'].items():
        assert ctx['files'][name] == pin
    expected = dict(base['files'])
    for kind in ('source', 'object'):
        assert row[kind] not in expected
        expected[row[kind]] = {'sha256': row[kind + '_sha256'], 'bytes': row[kind + '_bytes']}
    assert expected == ctx['files']
    for key, ckey in (('compiler_sha256', 'expected_compiler_sha256'),
                      ('checker_sha256', 'expected_checker_sha256'),
                      ('checker_commit', 'checker_source_commit')):
        assert ctx['runtime'][key] == base['runtime'][key] == c[ckey]

    # Preserve the accepted250 helper's single-source staging contract.
    # Its only adaptation is the literal NEW target name; every function is exact.
    base_plan = copy.deepcopy(c)
    base_plan['accepted_context'] = c['base250_context']
    base_plan['modules'] = base['modules']
    base_plan['verified_dependency_count'] = 250
    base_plan['files'] = dict(base['files'])
    target = c['targets'][NEW]
    assert target['source'] not in base_plan['files']
    base_plan['files'][target['source']] = {
        'sha256': target['source_sha256'], 'bytes': target['source_bytes']}
    assert len(base_plan['files']) == 681
    delegate = runpy.run_path(str(repo / c['base250_restoration_helper']['path']),
                             run_name='copy_only_accepted250_nine_staging')
    payload, archive_path, recovery250, base_unchanged = delegate['restore'](
        base_plan, repo, out, download_pinned_artifact, sha)
    assert recovery250['status'] == 'EXACT_250_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'

    raw_records = {}
    assert len(group['files']) == 25
    for name, pin in group['files'].items():
        safe(name)
        raw_records[name] = read(pin)
    roles = group['roles']
    assert len(set(group['files'][name]['path'] for name in group['files'])) == 25
    assert all(name in raw_records for name in roles.values())
    master = json.loads(raw_records[roles['master']])
    original = json.loads(raw_records[roles['target']])
    config = json.loads(raw_records[roles['config']])
    sidecar = json.loads(raw_records[roles['sidecar']])
    publication = json.loads(raw_records[roles['pair_manifest']])
    copied = json.loads(raw_records[roles['recovery']])
    copy_guard = json.loads(raw_records[roles['copy_guard']])
    copy_manifest = json.loads(raw_records[roles['copy_receipt_manifest']])
    old_manifest = json.loads(raw_records[roles['original_receipt_manifest']])
    provenance = row['provenance']

    assert provenance['original_run'] == 51590391089
    assert provenance['original_receipt_commit'] == ORIGINAL_RECEIPT
    assert provenance['publication_commit'] == ORIGINAL_SOURCE
    assert provenance['portable_commit'] == COPY_RECEIPT
    assert provenance['selector'] == ['targets', OLD]
    assert group['original_acceptance']['source_commit'] == ORIGINAL_SOURCE
    assert group['original_acceptance']['receipt_commit'] == ORIGINAL_RECEIPT
    assert group['original_acceptance']['run'] == 51590391089
    assert group['copy_recovery']['source_commit'] == COPY_SOURCE
    assert group['copy_recovery']['receipt_commit'] == COPY_RECEIPT
    assert group['copy_recovery']['run'] == 51757108254
    assert digest(raw_records[roles['master']]) == provenance['master']['sha256']
    assert digest(raw_records[roles['target']]) == provenance['target']['sha256']
    assert master['source_commit'] == ORIGINAL_SOURCE
    assert master['status'] == 'passed' and set(master['targets']) == {OLD}
    assert master['completed_targets'] == [OLD] and master['targets'][OLD] == original
    assert original['module'] == OLD
    assert original['status'] == 'passed' and original['stage'] == 'complete'
    assert config['target_order'] == [OLD] and set(config['targets']) == {OLD}
    binding = config['targets'][OLD]
    assert original['source_sha256'] == binding['source_sha256'] == row['source_sha256']
    assert original['object_sha256'] == row['object_sha256']
    assert binding['source'] == row['source'] and binding['object'] == row['object']
    assert binding['imports'] == row['imports']
    assert original['endpoints'] == binding['endpoints'] == provenance['endpoints']
    assert original['axioms'] == original['build_axioms'] == provenance['axioms']
    assert len(original['endpoints']) == 2
    assert set(original['axioms']) == set(original['endpoints'])
    assert all(values == ['propext', 'Quot.sound'] for values in original['axioms'].values())
    for key in ('source_unchanged', 'object_unchanged', 'object_unchanged_after_replay',
                'strict_object_and_replayed_object_identical'):
        assert original[key] is True
    assert master['strict_objects_and_replayed_objects_identical'] is True
    assert master['compiler_sha256'] == config['expected_compiler_sha256'] == c['expected_compiler_sha256']
    assert master['checker_sha256'] == config['expected_checker_sha256'] == c['expected_checker_sha256']
    assert master['checker_commit'] == config['checker_source_commit'] == c['checker_source_commit']
    assert master['compiler'] == group['compiler'] and master['checker'] == group['checker']
    assert master['dependency_compilation'] is False
    assert master['dependency_replays_repeated'] is False
    assert master['old_receipts_rebound'] is False
    assert config['dependency_compilation_permitted'] is False
    assert config['dependency_replay_repeated'] is False and config['main_mutation_permitted'] is False
    assert digest(raw_records[roles['config']]) == master['manifest_sha256']
    assert len(master['modules']) == provenance['original_dependency_count'] == 130
    assert master['modules'] == config['modules']
    for name, old in master['modules'].items():
        current = ctx['modules'][name]
        for key in ('source_sha256', 'object_sha256', 'imports'):
            assert old[key] == current[key]

    original_output = '/home/runner/work/_temp/d13-even-nine-interval'
    assert original['source'] == original_output + '/payload/' + row['source']
    assert original['object'] == original_output + '/payload/' + row['object']
    assert master['actions'] == [original['build'], original['replay'], original['endpoint_audit']]
    action_specs = [
        ('build', 'strict-build-0', 'strict_action', 'strict_log',
         [master['compiler'], '-j1', '-DwarningAsError=true', '-o', original['object'], original['source']]),
        ('replay', 'official-same-object-replay-0', 'replay_action', 'replay_log',
         [master['checker'], OLD]),
        ('endpoint_audit', 'audit-imported-endpoints-0', 'audit_action', 'audit_log',
         [master['compiler'], '-j1', '-DwarningAsError=true', original_output + '/AuditTarget0.lean']),
    ]
    for key, stem, action_role, log_role, command in action_specs:
        action = original[key]
        assert action == json.loads(raw_records[roles[action_role]])
        assert action['name'] == stem and action['command'] == command
        assert action['status'] == 'passed' and action['exit_code'] == 0
        assert action['wall_timeout'] is False
        assert action['cpu_limit_seconds'] == 1200 and action['wall_limit_seconds'] == 1210
        assert action['address_space_limit_bytes'] == 8 * 1024**3
        assert action['LEAN_NUM_THREADS'] == '1' and len(action['cpu_affinity']) == 1
        assert action['cwd'] == original_output + '/payload/sources'
        assert action['LEAN_PATH'] == original_output + '/payload/lib'
        assert action['log'] == original_output + '/' + stem + '.log'
        log = raw_records[roles[log_role]]
        assert digest(log) == action['log_sha256']
        if key != 'replay':
            assert printed_axioms(log) == original['axioms']
    audit_source = raw_records[roles['audit_source']]
    assert digest(audit_source) == original['audit_source_sha256']
    assert re.findall(r'^import\s+(\S+)$', audit_source.decode(), re.M) == [OLD]
    assert re.findall(r'^#print axioms\s+(\S+)$', audit_source.decode(), re.M) == original['endpoints']
    assert old_manifest['source_commit'] == ORIGINAL_SOURCE
    assert old_manifest['status'] == 'passed' and old_manifest['completed_targets'] == [OLD]
    assert old_manifest['run_id'] == '51590391089'
    for member, expected_hash in old_manifest['sha256'].items():
        assert digest(raw_records['original-pair/original/' + member]) == expected_hash

    assert publication['status'] == copied['status'] == 'ORIGINAL_ACCEPTED_PAIR_EXACT_COPY_COMPLETE'
    assert publication['proof_execution'] is False
    assert publication['recovery_source_commit'] == COPY_SOURCE
    assert publication['original_source_commit'] == ORIGINAL_SOURCE
    assert publication['original_receipt_commit'] == ORIGINAL_RECEIPT
    assert publication['pair'] == sidecar == copied['pair']
    assert sidecar['module'] == OLD and sidecar['source_sha256'] == row['source_sha256']
    assert sidecar['source_bytes'] == row['source_bytes']
    assert sidecar['object_sha256'] == row['object_sha256']
    assert sidecar['object_bytes'] == row['object_bytes'] == 1218064
    assert sidecar['original_source_commit'] == ORIGINAL_SOURCE
    assert sidecar['original_receipt_commit'] == ORIGINAL_RECEIPT
    assert sidecar['original_run'] == 51590391089
    assert sidecar['original_master_sha256'] == provenance['master']['sha256']
    assert sidecar['original_target_sha256'] == provenance['target']['sha256']
    assert sidecar['original_axioms'] == original['axioms']
    assert sidecar['original_imports'] == row['imports']
    assert sidecar['old_object_recompilations'] == sidecar['old_object_replays'] == 0
    assert sidecar['new_proof_acceptance_claim'] is False
    assert copied['compiler_calls'] == copied['checker_calls'] == copied['query_calls'] == 0
    assert copied['old_proof_repeated'] is False
    assert copied['original130_import_pairs_match_selected_context'] is True
    assert copied['original_object_extractions'] == sidecar['archive_object_extractions'] == 1
    assert copy_guard['status'] == 'RETURNED_COPY_SUCCESS' and copy_guard['invocations'] == 1
    assert copy_guard['recovery_source_commit'] == COPY_SOURCE
    assert copy_guard['original_run'] == 51590391089
    assert copy_guard['proof_calls'] == copy_guard['query_calls'] == 0
    assert copy_manifest['status'] == publication['status']
    assert copy_manifest['recovery_source_commit'] == COPY_SOURCE
    assert copy_manifest['recovery_run_id'] == '51757108254' and copy_manifest['run_attempt'] == '1'
    assert copy_manifest['original_source_commit'] == ORIGINAL_SOURCE
    assert copy_manifest['original_receipt_commit'] == ORIGINAL_RECEIPT
    assert copy_manifest['original_run_id'] == 51590391089
    assert copy_manifest['new_proof_acceptance'] is False
    assert copy_manifest['compiler_calls'] == copy_manifest['checker_calls'] == copy_manifest['query_calls'] == 0
    for member, expected_hash in copy_manifest['sha256'].items():
        assert digest(raw_records[member]) == expected_hash
    for member, pin in publication['files'].items():
        value = raw_records['original-pair/' + member]
        assert len(value) == pin['bytes'] and digest(value) == pin['sha256']

    artifact = sidecar['original_artifact']
    assert artifact == provenance['original_artifact']
    assert artifact['id'] == 17769642771 and artifact['bytes'] == 21274410
    assert artifact['sha256'] == 'b886123b4e3d7f684064ed245c86b0b27139f5a7ecd234cb970759f63e3739a7'
    metadata = json.loads(raw_records['artifact-metadata.json'])
    assert metadata['id'] == artifact['id'] and metadata['name'] == artifact['name']
    assert metadata['size_in_bytes'] == artifact['bytes']
    assert metadata['digest'] == 'sha256:' + artifact['sha256']
    assert metadata['workflow_run']['id'] == 51590391089
    assert metadata['workflow_run']['head_sha'] == ORIGINAL_SOURCE
    attempts = json.loads(raw_records['download-attempts.json'])
    assert attempts == [{'attempt': 1, 'status': 'EXACT_ZIP_DOWNLOADED', 'bytes': artifact['bytes']}]

    source = raw_records[roles['source']]
    assert len(source) == row['source_bytes'] and digest(source) == row['source_sha256']
    assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', source.decode(), re.M) == row['imports']
    encoded = raw_records[roles['encoded_object']]
    encoding = provenance['encoding']
    assert group['encoded_object']['blob'] == encoding['blob']
    assert len(encoded) == encoding['bytes'] == sidecar['base64_bytes']
    assert digest(encoded) == encoding['sha256'] == sidecar['base64_sha256']
    compressed = base64.b64decode(b''.join(encoded.split()), validate=True)
    assert len(compressed) == encoding['gzip_bytes'] == sidecar['gzip_bytes']
    assert digest(compressed) == encoding['gzip_sha256'] == sidecar['gzip_sha256']
    assert 0 < row['object_bytes'] <= OBJECT_LIMIT
    with gzip.GzipFile(fileobj=io.BytesIO(compressed)) as stream:
        obj = stream.read(row['object_bytes'] + 1)
        assert not stream.read(1)
    assert len(obj) == row['object_bytes'] and digest(obj) == row['object_sha256']
    for member, data in ((row['source'], source), (row['object'], obj)):
        rel = safe(member); path = payload / rel.as_posix()
        assert not path.exists() and not path.is_symlink()
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open('xb') as stream:
            stream.write(data)
        path.chmod(0o444)
    evidence = out / 'nine-interval-original-evidence'
    assert not evidence.exists() and not evidence.is_symlink()
    evidence.mkdir()
    for member, data in raw_records.items():
        path = evidence / safe(member).as_posix()
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open('xb') as stream:
            stream.write(data)
        path.chmod(0o444)

    expected_files = dict(ctx['files'])
    assert target['source'] not in expected_files
    expected_files[target['source']] = {
        'sha256': target['source_sha256'], 'bytes': target['source_bytes']}
    assert expected_files == c['files'] and len(expected_files) == 683
    for member, pin in expected_files.items():
        path = payload / member
        assert path.is_file() and not path.is_symlink()
        assert pin.get('bytes') is None or path.stat().st_size == pin['bytes']
        assert sha(path) == pin['sha256']
    expected_objects = {entry['object'] for entry in ctx['modules'].values()}
    actual_objects = {path.relative_to(payload).as_posix()
                      for path in (payload / 'lib').rglob('*.olean')}
    assert expected_objects == actual_objects and len(actual_objects) == 251

    def unchanged():
        base_unchanged()
        for path, (expected_hash, size) in watched.items():
            assert path.is_file() and not path.is_symlink()
            assert path.stat().st_size == size and sha(path) == expected_hash
        for member, pin in group['files'].items():
            path = evidence / member
            assert path.is_file() and not path.is_symlink()
            assert path.stat().st_size == pin['bytes'] and sha(path) == pin['sha256']
        assert sha(payload / row['source']) == row['source_sha256']
        assert sha(payload / row['object']) == row['object_sha256']
    unchanged()
    recovery = {
        'status': 'EXACT_251_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS',
        'base250_recovery': recovery250,
        'accepted_context_sha256': digest(context_raw),
        'base250_context_sha256': digest(base_raw),
        'original_nine_interval_group_sha256': digest(group_raw),
        'copied_original_pairs': 250,
        'copied_additional_accepted_pair': {
            'module': OLD, 'source_sha256': row['source_sha256'],
            'object_sha256': row['object_sha256'], 'object_bytes': row['object_bytes'],
            'original_source_commit': ORIGINAL_SOURCE,
            'original_receipt_commit': ORIGINAL_RECEIPT, 'original_run': 51590391089,
            'original_master_status': master['status'],
            'master_sha256': digest(raw_records[roles['master']]),
            'target_sha256': digest(raw_records[roles['target']]),
            'portable_copy_source_commit': COPY_SOURCE,
            'portable_copy_receipt_commit': COPY_RECEIPT,
            'portable_copy_run': 51757108254, 'new_proof_acceptance_claim': False,
        },
        'original_receipts_rewritten': False, 'old_module_records_preserved': True,
        'dependency_compilations': 0, 'dependency_replays': 0,
        'historical_failures_and_native_qualifications_preserved': True,
    }
    (out / 'accepted251-recovery.json').write_text(json.dumps(recovery, indent=2) + '\n')
    return payload, archive_path, recovery, unchanged
