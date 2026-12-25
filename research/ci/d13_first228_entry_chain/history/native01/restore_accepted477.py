#!/usr/bin/env python3
"""Copy-only477 accepted pairs. Compile only the four caller targets elsewhere."""
from pathlib import Path, PurePosixPath
import base64, copy, gzip, hashlib, io, json, os, re, runpy

CONTEXT_SHA = '01e3801152bf99b96f7c549c2779c16ee30e63f803fca0d31573083a5742ecf0'
BASE253_SHA = 'fbcf065218620610aa5ff7171d526ad8cbfa478981a9ed5ca04db6d0b703b386'
BASE_HELPER_SHA = 'a78037c9bdcb7921d04c275d6bd9e8f5a8a033fe8266c14ec1c098914f9b15a8'
TRANSPORT_SHA = 'f323c47229ec4fbdea403f89552eb4cad1e4ce9fe26fa4cbac9ead58adbbdbea'
PUBLISHER_SHA = 'bbc69e609a9b98519cda5af1b029ab442c354934fc5405326d55a2ffef72c7f2'
OBJECT_LIMIT = 32 * 1024**2
OLD = 'P196.UniformSixRelaxationProbe.EvenNineIntervalTurn'
ORIGINAL_SOURCE = 'c271a7e966a486131c1f7939002ea79be981025c'
ORIGINAL_RECEIPT = '348579ef6500c3fbc5f3a56820a1d4c814374ff8'
COPY_SOURCE = 'fce9204ec61a9ae5e56f9ffc06e2169ea51e3f74'
COPY_RECEIPT = 'ab74466f5293a36ffadf17f386f0cfd7bd45314a'
MODULE = 'P196.UniformSixRelaxationProbe.FourStepTurn'
CACHE_MODULES = ['P196.UniformSixRelaxationProbe.SharedThird',
                 'P196.UniformSixRelaxationProbe.OddExtremalTurn']
MODERN = set(["P196.UniformSixRelaxationProbe.NormalizedFourSupport","P196.UniformSixRelaxationProbe.FiniteNormalizedFullPorts","P196.UniformSixRelaxationProbe.NormalizedEvenNineIntervalTurn","P196.UniformSixRelaxationProbe.NormalizedZeroInletEnvelope","P196.UniformSixRelaxationProbe.SavedFiveHistorySeedCoverage","P196.UniformSixRelaxationProbe.SavedFourHistoryIndexedChecks","P196.UniformSixRelaxationProbe.SavedFourHistoryTables","P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks","P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog00","P196.UniformSixRelaxationProbe.RetainedFourArrowSavedFive","P196.UniformSixRelaxationProbe.NormalizedFourStepTurn","P196.UniformSixRelaxationProbe.NormalizedBoundarySeeds","P196.UniformSixRelaxationProbe.EvenEightTwelveLowZeroTurn","P196.UniformSixRelaxationProbe.SavedCore159Adjacency"])
LEGACY_TWO = {OLD, MODULE}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def git_digest(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode('ascii') + b'\0' + data).hexdigest()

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


def restore_nine(c, repo, out, payload, sha, ctx, public):
    read = public
    group = json.loads(public(c['original_nine_interval_group']))
    row = ctx['modules'][OLD]
    assert row == group['row'] and row['new_compilation'] is False
    assert group['module'] == OLD and group['kind'] == 'hosted_original_artifact_copy'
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


    def unchanged():
        for member, pin in group['files'].items():
            path = evidence / member
            assert path.is_file() and not path.is_symlink()
            assert path.stat().st_size == pin['bytes'] and sha(path) == pin['sha256']
    unchanged()
    return unchanged

def restore_four(c, repo, out, payload, sha, ctx, public, put, hardlink, pair_tuple):
    group = json.loads(public(c['original_four_step_group']))
    row = ctx['modules'][MODULE]
    base = ctx
    assert group['module'] == MODULE and group['accepted_row'] == row
    assert group['original_dependency_count'] == 132
    assert row['new_compilation'] is False
    assert group['original_master_status'] == 'passed'
    assert group['original_dependency_compilation'] is True
    assert group['original_cache_reconstruction_modules'] == CACHE_MODULES
    publication = json.loads(public(group['publication_manifest']))
    prior_intake = json.loads(public(group['publication_intake']))
    custody = json.loads(public(group['custody']))
    assert custody['accepted_row'] == row
    assert custody['status'] == 'PASS_REUSE_ORIGINAL_PROOF_NO_NEW_DECODE'
    assert prior_intake['status'] == 'ACTUAL_REPORTS_ONLY_PUBLICATION_PASS_ALL25_CLOUD_FILES_REHASHED'
    assert prior_intake['permanent_commit'] == group['original_publication_commit']
    assert prior_intake['publication_manifest_sha256'] == group['publication_manifest']['sha256']
    assert prior_intake['exact_cloud_file_readback_count'] == 25
    assert publication['status'] == 'BYTES_PRESERVED_FROM_EXPLICIT_ACCEPTED_RECEIPTS'
    assert publication['original_gate_status'] == 'passed'
    assert publication['source_commit'] == group['original_source_commit']
    assert publication['publication_helper_sha256'] == PUBLISHER_SHA
    assert set(publication['files']) == set(group['publication_files'])
    published_raw = {}
    for member, pin in group['publication_files'].items():
        assert publication['files'][member] == {'sha256': pin['sha256'], 'bytes': pin['bytes']}
        published_raw[member] = public(pin)
    assert len(published_raw) == 25
    root = Path(group['original_output'])
    assert root == Path('/home/runner/work/_temp/d13-four-step-turn')
    assert root.parent == Path(os.environ['RUNNER_TEMP']).resolve()
    assert root != out and not root.exists() and not root.is_symlink()
    root.mkdir()
    raw_records = {}
    for name, pin in group['records'].items():
        raw_records[name] = public(pin)
        put(root, name, raw_records[name])
    assert len(raw_records) == 17
    for evidence in publication['raw_evidence']:
        original_path = Path(evidence['original_path'])
        name = original_path.relative_to(root).as_posix()
        assert raw_records[name] == published_raw[evidence['file']]
        assert digest(raw_records[name]) == evidence['sha256']
        assert len(raw_records[name]) == evidence['bytes']
    master = json.loads(raw_records['strict-object-verification.json'])
    pins = json.loads(raw_records['source_pins.json'])
    actual = json.loads(raw_records['target-0.json'])
    assert digest(raw_records['strict-object-verification.json']) == group['original_master_sha256']
    assert digest(raw_records['target-0.json']) == group['original_target_sha256']
    assert digest(raw_records['source_pins.json']) == group['original_pins_sha256']
    assert master['manifest_sha256'] == group['original_pins_sha256'] == publication['source_pins_sha256']
    assert publication['original_master_sha256'] == group['original_master_sha256']
    assert master['status'] == 'passed' and master['source_commit'] == group['original_source_commit']
    assert master['dependency_compilation'] is True
    assert master['dependency_replays_repeated'] is False
    assert master['completed_targets'] == pins['target_order'] == [MODULE]
    assert master['targets'][MODULE] == actual
    assert master['modules'] == pins['modules'] and len(master['modules']) == 132
    for name, old in master['modules'].items():
        assert name in base['modules'] and pair_tuple(old) == pair_tuple(base['modules'][name])
    assert master['compiler_sha256'] == c['expected_compiler_sha256']
    assert master['checker_sha256'] == c['expected_checker_sha256']
    assert master['checker_commit'] == c['checker_source_commit']
    assert master['LEAN_NUM_THREADS'] == '1'

    # Only the FourStep encoded object is decoded. Both original reconstructed
    # dependencies are already present in exact accepted245 and are hardlinked.
    spec = publication['published'][MODULE]
    assert spec == group['original_published_spec']
    assert prior_intake['objects'][MODULE]['object_sha256'] == row['object_sha256']
    assert prior_intake['objects'][MODULE]['roundtrip_sha256'] == row['object_sha256']
    assert prior_intake['objects'][MODULE]['roundtrip_bytes'] == row['object_bytes']
    source = public(group['source'])
    encoded = public(group['encoded_object'])
    sidecar = json.loads(public(group['sidecar']))
    assert sidecar == spec
    assert digest(source) == row['source_sha256'] == spec['source_sha256']
    assert len(source) == row['source_bytes'] == spec['source_bytes']
    assert digest(encoded) == spec['base64_sha256'] and len(encoded) == spec['base64_bytes']
    compressed = base64.b64decode(b''.join(encoded.split()), validate=True)
    assert digest(compressed) == spec['gzip_sha256'] and len(compressed) == spec['gzip_bytes']
    with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode='rb') as stream:
        obj = stream.read(OBJECT_LIMIT + 1)
    assert 0 < len(obj) <= OBJECT_LIMIT
    assert len(obj) == row['object_bytes'] == spec['object_bytes']
    assert digest(obj) == row['object_sha256'] == spec['object_sha256'] == spec['roundtrip_sha256']
    src = put(payload, row['source'], source)
    objpath = put(payload, row['object'], obj)
    hardlink(src, root, 'payload/' + row['source'])
    hardlink(objpath, root, 'payload/' + row['object'])
    assert actual['source'] == str(root / 'payload' / row['source'])
    assert actual['object'] == str(root / 'payload' / row['object'])
    publisher_raw = public(c['publication_helper'])
    assert digest(publisher_raw) == PUBLISHER_SHA
    publisher = runpy.run_path(str(repo / c['publication_helper']['path']),
                              run_name='unchanged_original_publication_validators')
    originals = publisher['Inputs'](root)
    assert originals.document('strict-object-verification.json', group['original_master_sha256']) == master
    assert originals.document('source_pins.json', group['original_pins_sha256']) == pins
    checked = publisher['new_target'](originals, pins, master, MODULE)
    assert checked is not None and checked['selector'] == ['targets', MODULE]
    assert checked['axioms'] == actual['axioms'] == row['provenance']['axioms']
    assert actual['source_sha256'] == row['source_sha256'] and actual['object_sha256'] == row['object_sha256']
    assert set(master['cache_reconstruction']) == set(CACHE_MODULES)
    assert pins['cache_reconstruction_order'] == CACHE_MODULES
    for name in CACHE_MODULES:
        prior = base['modules'][name]
        cache = master['cache_reconstruction'][name]
        assert cache['source_sha256'] == prior['source_sha256']
        assert cache['actual_object_sha256'] == cache['expected_object_sha256'] == prior['object_sha256']
        assert cache['new_mathematical_result'] is False
        assert cache['fresh_official_replay'] is False and cache['repeated_official_replay'] is False
        for kind in ('source', 'object'):
            path = payload / prior[kind]
            assert path.is_file() and not path.is_symlink() and sha(path) == prior[kind + '_sha256']
            hardlink(path, root, 'payload/' + prior[kind])
        recovered = publisher['recovered_target'](originals, pins, master, name)
        assert recovered is not None and recovered['selector'] == ['cache_reconstruction', name]
    originals.unchanged()


    return originals.unchanged

def restore_legacy208(c, repo, out, payload, sha, ctx, public, put):
    plan = json.loads(public(c['four_visible_copy_plan']))
    transport_raw = public(plan['transport'])
    assert digest(transport_raw) == TRANSPORT_SHA
    transport = json.loads(transport_raw)
    prior = json.loads(public(plan['context']))
    review = json.loads(public(plan['review']))
    assert review['status'] == 'PASS_COPY_ONLY_METADATA_CUSTODY'
    assert plan['qualification'] == transport['qualifications']
    assert len(prior['modules']) == 449 and len(prior['files']) == 1078
    assert len(transport['module_rows']) == transport['added_pair_count'] == 208
    for module, row in prior['modules'].items():
        current = ctx['modules'][module]
        for key in ('source_sha256', 'object_sha256', 'imports'):
            assert current[key] == row[key]
    metadata = {name: json.loads(public(pin)) for name, pin in plan['metadata'].items()}
    global_rank = metadata['fourvisible_rank_original_master']
    assert global_rank['status'] == 'passed'
    assert global_rank['source_commit'] == '166cf83d7efb55562122d201d8449ee8d36156b7'
    assert str(global_rank['workflow_run']) == '51652895996'
    receipt_data = {}
    assert len(plan['rank_receipts']) == 1791
    for pin in plan['rank_receipts']:
        key = (pin['module'], pin['original_path'].split('/')[-1])
        assert key not in receipt_data
        receipt_data[key] = public(pin)
    materials = {}
    for pin in plan['materials']:
        key = (pin['module'], pin['role'])
        assert key not in materials
        materials[key] = pin
    assert len(materials) == 416
    recovered = {}
    for module, original in transport['module_rows'].items():
        row = ctx['modules'][module]
        assert row == prior['modules'][module] and row['new_compilation'] is False
        assert row['source_sha256'] == original['lean']['sha256']
        assert row['object_sha256'] == original['olean']['sha256']
        assert row['imports'] == original['imports']
        source = public(materials[(module, 'source')])
        assert len(source) == row['source_bytes'] and digest(source) == row['source_sha256']
        assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', source.decode(), re.M) == row['imports']
        pin = materials[(module, 'object_transport')]
        encoded = public(pin)
        assert pin['blob'] == original['object_locator']['git_blob']
        assert pin['sha256'] == original['object_locator'].get('sha256')
        if pin['encoding'] == 'raw':
            obj = encoded
        else:
            assert pin['encoding'] == 'gzip-base64'
            compressed = base64.b64decode(b''.join(encoded.split()), validate=True)
            with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode='rb') as stream:
                obj = stream.read(row['object_bytes'] + 1)
                assert not stream.read(1)
        assert 0 < len(obj) <= OBJECT_LIMIT
        assert len(obj) == row['object_bytes'] and digest(obj) == row['object_sha256']
        if original['group'] == 'RANK_NEW199':
            accepted = original['acceptance']
            record = accepted['global_record']
            assert record == global_rank['targets'][module]
            assert record['status'] == 'passed'
            assert record['source_sha256'] == row['source_sha256']
            assert record['object_sha256'] == row['object_sha256']
            execution_raw = receipt_data[(module, 'execution.json')]
            assert digest(execution_raw) == accepted['module_master']['sha256'] == record['receipt_sha256']
            execution = json.loads(execution_raw)
            target = json.loads(receipt_data[(module, 'target-0.json')])
            assert execution['status'] == 'passed' and execution['source_commit'] == global_rank['source_commit']
            assert execution['completed_targets'] == [module]
            assert execution['targets'][module] == target
            assert target['status'] == 'passed' and target['stage'] == 'complete'
            assert target['source_sha256'] == row['source_sha256']
            assert target['object_sha256'] == row['object_sha256']
            assert target['strict_object_and_replayed_object_identical'] is True
            assert target['endpoints'] == original['endpoints']
            for key, stem in (('build','strict-build-0'), ('replay','official-same-object-replay-0'),
                              ('endpoint_audit','audit-imported-endpoints-0')):
                action = json.loads(receipt_data[(module, stem + '.json')])
                assert target[key] == action and action in execution['actions']
                assert action['status'] == 'passed' and action['exit_code'] == 0
                assert action['wall_timeout'] is False
                log = receipt_data[(module, stem + '.log')]
                assert digest(log) == action['log_sha256']
                if key != 'replay':
                    assert printed_axioms(log) == target['axioms']
            assert all(set(values) <= {'propext','Classical.choice','Quot.sound'}
                       for values in target['axioms'].values())
        put(payload, row['source'], source)
        put(payload, row['object'], obj)
        recovered[module] = {'source_sha256': row['source_sha256'],
                             'object_sha256': row['object_sha256'],
                             'original_group': original['group'],
                             'old_proof_calls': 0}
    assert len(recovered) == 208
    return recovered, plan['qualification']

def restore(c, repo, out, download, sha):
    watched = {}
    def public(pin):
        path = repo.joinpath(*safe(pin['path']).parts)
        assert path.is_file() and not path.is_symlink()
        data = path.read_bytes()
        assert 0 <= len(data) <= OBJECT_LIMIT and len(data) == pin['bytes']
        if pin.get('sha256') is None:
            assert c['public_git_files'][pin['path']] == {'blob': pin['blob'], 'bytes': pin['bytes']}
            assert git_digest(data) == pin['blob']
        else:
            assert c['public_files'][pin['path']] == {'sha256': pin['sha256'], 'bytes': pin['bytes']}
            assert digest(data) == pin['sha256']
        watched[path] = (pin.get('sha256'), pin.get('blob'), pin['bytes'])
        return data
    def put(root, name, data):
        path = root.joinpath(*safe(name).parts)
        path.parent.mkdir(parents=True, exist_ok=True)
        assert not path.exists() and not path.is_symlink()
        with path.open('xb') as stream: stream.write(data)
        path.chmod(0o444)
        return path
    def hardlink(src, root, name):
        path = root.joinpath(*safe(name).parts)
        path.parent.mkdir(parents=True, exist_ok=True)
        assert not path.exists() and not path.is_symlink()
        os.link(src, path)
        return path
    def pair_tuple(row):
        return (row['source_sha256'], row['object_sha256'], row['imports'])
    context_raw = public(c['accepted_context'])
    base_raw = public(c['base253_context'])
    assert digest(context_raw) == CONTEXT_SHA and digest(base_raw) == BASE253_SHA
    ctx, base253 = json.loads(context_raw), json.loads(base_raw)
    assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 477
    assert len(ctx['files']) == 1134
    assert len(base253['modules']) == 253 and len(base253['files']) == 686
    for module, row in base253['modules'].items(): assert ctx['modules'][module] == row
    for name, pin in base253['files'].items(): assert ctx['files'][name] == pin
    assert ctx['runtime'] == base253['runtime']
    assert len(c['target_order']) == 4 and set(c['targets']) == set(c['target_order'])
    assert not set(c['targets']) & set(ctx['modules'])
    plan208 = json.loads(public(c['four_visible_copy_plan']))
    legacy_names = {pin['module'] for pin in plan208['materials']}
    assert len(legacy_names) == 208
    assert set(ctx['modules']) == set(base253['modules']) | MODERN | LEGACY_TWO | legacy_names
    assert len(MODERN) == 14
    old_plan = copy.deepcopy(c)
    old_plan['accepted_context'] = c['base253_context']
    old_plan['verified_dependency_count'] = 253
    old_plan['modules'] = base253['modules']
    old_plan['target_order'] = c['target_order'][:2]
    old_plan['targets'] = {module: c['targets'][module] for module in old_plan['target_order']}
    old_plan['files'] = dict(base253['files'])
    for row in old_plan['targets'].values():
        old_plan['files'][row['source']] = {'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert len(old_plan['files']) == 688
    assert digest(public(c['base253_restoration_helper'])) == BASE_HELPER_SHA
    original = runpy.run_path(str(repo / c['base253_restoration_helper']['path']),
                              run_name='unchanged_original_accepted253_restore')
    payload, archive_path, recovery253, base_unchanged = original['restore'](
        old_plan, repo, out, download, sha)
    assert recovery253['status'] == 'EXACT_253_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'
    base_recovery = recovery253['base251_recovery']['base250_recovery']['base245_recovery']['base241_recovery']['base188_recovery']['base148_recovery']
    old_nine_unchanged = restore_nine(c, repo, out, payload, sha, ctx, public)
    old_four_unchanged = restore_four(c, repo, out, payload, sha, ctx, public, put, hardlink, pair_tuple)
    legacy208, qualifications = restore_legacy208(c, repo, out, payload, sha, ctx, public, put)
    publisher_raw = public(c['publication_helper'])
    assert digest(publisher_raw) == PUBLISHER_SHA
    publisher = runpy.run_path(str(repo / c['publication_helper']['path']),
                              run_name='unchanged_accepted_target_validator')
    recovered, original_contexts, seen_groups = {}, [], set()
    assert len(c['entry_groups']) == 8
    for group in c['entry_groups']:
        label = group['label']
        assert label not in seen_groups
        seen_groups.add(label)
        root = Path(group['original_output'])
        assert root.is_absolute() and root.parent == Path(os.environ['RUNNER_TEMP']).resolve()
        assert str(root).startswith('/home/runner/work/_temp/d13-')
        assert root not in {out, Path(base_recovery['original_paths_preserved_under'])}
        assert not root.exists() and not root.is_symlink()
        root.mkdir()
        raw_records = {}
        for member, pin in group['records'].items():
            data = public(pin)
            raw_records[member] = data
            put(root, member, data)
        master = json.loads(raw_records['strict-object-verification.json'])
        pins = json.loads(raw_records['source_pins.json'])
        for pin in group.get('evidence', []): public(pin)
        receipt_manifest = json.loads(raw_records['receipt_manifest.json'])
        assert receipt_manifest['status'] == master['status']
        assert receipt_manifest['source_commit'] == master['source_commit']
        assert receipt_manifest['completed_targets'] == master['completed_targets']
        for member, expected in receipt_manifest['sha256'].items():
            assert member in raw_records and digest(raw_records[member]) == expected
        assert digest(raw_records['strict-object-verification.json']) == group['master_sha256']
        assert digest(raw_records['source_pins.json']) == master['manifest_sha256']
        assert master['status'] == group['original_master_status']
        assert master['source_commit'] == group['original_source_commit']
        assert master['modules'] == pins['modules']
        assert len(master['modules']) == group['original_dependency_count']
        assert master['compiler_sha256'] == c['expected_compiler_sha256']
        assert master['checker_sha256'] == c['expected_checker_sha256']
        assert master['checker_commit'] == c['checker_source_commit']
        assert master.get('LEAN_NUM_THREADS') == '1'
        for module, old in master['modules'].items():
            assert module in ctx['modules']
            assert pair_tuple(old) == pair_tuple(ctx['modules'][module])
        originals = publisher['Inputs'](root)
        assert originals.document('strict-object-verification.json', group['master_sha256']) == master
        assert originals.document('source_pins.json', master['manifest_sha256']) == pins
        assert group['modules'] and set(group['modules']) <= MODERN
        for module in group['modules']:
            assert module not in recovered
            row = ctx['modules'][module]
            actual = master['targets'][module]
            binding = pins['targets'][module]
            spec = group['pairs'][module]
            index = pins['target_order'].index(module)
            assert actual['status'] == 'passed' and actual['stage'] == 'complete'
            assert json.loads(raw_records['target-' + str(index) + '.json']) == actual
            if module == 'P196.UniformSixRelaxationProbe.NormalizedFourStepTurn':
                # Preserve the original SOURCE03 nested provenance schema.
                provenance = row['provenance']
                for original_key, member in (
                        ('original_master', 'strict-object-verification.json'),
                        ('original_target', 'target-' + str(index) + '.json')):
                    original_pin = provenance[original_key]
                    staged_pin = group['records'][member]
                    assert original_pin['blob'] == staged_pin['blob']
                    assert original_pin['sha256'] == staged_pin['sha256']
                    assert original_pin['bytes'] == staged_pin['bytes']
                    assert original_pin['commit'] == group['original_receipt_commit']
                original_master_sha256 = provenance['original_master']['sha256']
                original_target_sha256 = provenance['original_target']['sha256']
            else:
                original_master_sha256 = row['provenance']['master_sha256']
                original_target_sha256 = row['provenance']['target_sha256']
            assert original_master_sha256 == group['master_sha256']
            assert original_target_sha256 == digest(raw_records['target-' + str(index) + '.json'])
            assert row['provenance']['source_commit'] == group['original_source_commit']
            assert row['provenance']['receipt_commit'] == group['original_receipt_commit']
            assert row['provenance']['selector'] == ['targets', module]
            assert actual['source_sha256'] == binding['source_sha256'] == row['source_sha256']
            assert actual['object_sha256'] == row['object_sha256']
            assert binding['source'] == row['source'] and binding['object'] == row['object']
            assert binding['imports'] == row['imports']
            assert spec['object_sha256'] == row['object_sha256']
            assert spec['object_bytes'] == row['object_bytes']
            source = public(spec['source'])
            assert digest(source) == row['source_sha256'] and len(source) == row['source_bytes']
            assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', source.decode(), re.M) == row['imports']
            encoded = public(spec['encoded_object'])
            compressed = base64.b64decode(b''.join(encoded.split()), validate=True)
            if spec.get('gzip_sha256') is not None:
                assert digest(compressed) == spec['gzip_sha256']
                assert len(compressed) == spec['gzip_bytes']
            with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode='rb') as stream:
                obj = stream.read(OBJECT_LIMIT + 1)
            assert 0 < len(obj) <= OBJECT_LIMIT
            assert len(obj) == row['object_bytes'] and digest(obj) == row['object_sha256']
            src = payload / row['source']
            if src.exists():
                assert module in MODERN  # exact accepted source staged by unchanged251 helper
                assert src.is_file() and not src.is_symlink()
                assert src.read_bytes() == source
            else:
                put(payload, row['source'], source)
            object_path = put(payload, row['object'], obj)
            hardlink(src, root, 'payload/' + row['source'])
            hardlink(object_path, root, 'payload/' + row['object'])
            assert actual['source'] == str(root / 'payload' / row['source'])
            assert actual['object'] == str(root / 'payload' / row['object'])
            for key, prefix in [('build', 'strict-build-'), ('replay', 'official-same-object-replay-'),
                                ('endpoint_audit', 'audit-imported-endpoints-')]:
                action = actual[key]
                assert json.loads(raw_records[prefix + str(index) + '.json']) == action
                assert action in master['actions']
                assert action['exit_code'] == 0 and action['status'] == 'passed'
                assert action['wall_timeout'] is False
                assert action['cpu_limit_seconds'] == 1200 and action['wall_limit_seconds'] == 1210
                assert action['address_space_limit_bytes'] == 8 * 1024**3
                assert action['LEAN_NUM_THREADS'] == '1' and len(action['cpu_affinity']) == 1
                assert action['cwd'] == str(root / 'payload/sources')
                assert action['LEAN_PATH'] == str(root / 'payload/lib')
                assert action['log'] == str(root / (prefix + str(index) + '.log'))
                if key == 'build':
                    expected = [master['compiler'], '-j1', '-DwarningAsError=true',
                                '-o', actual['object'], actual['source']]
                elif key == 'replay':
                    expected = [master['checker'], module]
                else:
                    expected = [master['compiler'], '-j1', '-DwarningAsError=true',
                                str(root / ('AuditTarget' + str(index) + '.lean'))]
                assert action['command'] == expected
            checked = publisher['new_target'](originals, pins, master, module)
            assert checked is not None
            assert checked['axioms'] == actual['axioms'] == row['provenance']['axioms']
            assert checked['selector'] == ['targets', module]
            recovered[module] = {
                'source_sha256': row['source_sha256'], 'object_sha256': row['object_sha256'],
                'object_bytes': row['object_bytes'], 'master_sha256': group['master_sha256'],
                'target_sha256': original_target_sha256,
                'original_master_status': master['status'], 'original_output': str(root),
                'selected_raw_target_and_actions_unchanged': True,
                'source_object_same_as_original_accepted_bytes': True,
                'old_compiler_calls': 0, 'old_replay_calls': 0,
            }
        originals.unchanged()
        original_contexts.append(originals)

    assert set(recovered) == MODERN
    for module in c['target_order'][2:]:
        row = c['targets'][module]
        data = public({'path': row['public_source_path'], 'sha256': row['source_sha256'],
                       'bytes': row['source_bytes']})
        put(payload, row['source'], data)
    expected_files = dict(ctx['files'])
    for row in c['targets'].values():
        assert row['source'] not in expected_files
        expected_files[row['source']] = {'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert expected_files == c['files'] and len(expected_files) == 1138
    for name, pin in expected_files.items():
        path = payload / safe(name).as_posix()
        assert path.is_file() and not path.is_symlink()
        assert pin.get('bytes') is None or path.stat().st_size == pin['bytes']
        assert sha(path) == pin['sha256']
    expected_objects = {row['object'] for row in ctx['modules'].values()}
    actual_objects = {path.relative_to(payload).as_posix()
                      for path in (payload / 'lib').rglob('*.olean')}
    assert expected_objects == actual_objects and len(actual_objects) == 477
    def unchanged():
        base_unchanged()
        old_nine_unchanged()
        old_four_unchanged()
        for originals in original_contexts: originals.unchanged()
        for path, (expected, blob, size) in watched.items():
            assert path.is_file() and not path.is_symlink()
            data = path.read_bytes()
            assert len(data) == size
            assert digest(data) == expected if expected is not None else git_digest(data) == blob
        for module in MODERN | LEGACY_TWO | legacy_names:
            row = ctx['modules'][module]
            assert sha(payload / row['source']) == row['source_sha256']
            assert sha(payload / row['object']) == row['object_sha256']
    unchanged()
    recovery = {'status': 'EXACT_477_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS',
                'base253_recovery': recovery253, 'accepted_context_sha256': digest(context_raw),
                'additional_hosted_pairs': recovered, 'additional_legacy208': legacy208,
                'legacy_two': sorted(LEGACY_TWO), 'historical_qualifications': qualifications,
                'original_receipts_rebound': False, 'dependency_compilations': 0,
                'dependency_replays': 0, 'new_source_count': 4}
    (out / 'accepted477-recovery.json').write_text(json.dumps(recovery, indent=2) + '\n')
    return payload, archive_path, recovery, unchanged
