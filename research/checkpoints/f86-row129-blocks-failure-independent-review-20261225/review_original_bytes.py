from pathlib import Path, PurePosixPath
import hashlib
import json
import stat
import zipfile

ROOT = Path('/tmp/f86_row129_blocks_artifact_51710120308')
OUT = Path('/workspace/scratch/f86b97150128/row129_blocks_failure_independent_review_0001')
ARCHIVE = ROOT / 'P196_Row129_Blocks_51710120308_Original_Artifact.zip'
EXPECTED_SHA = '45bae3be49c5fd89dc4c6466a179a1dd05e5cef8f77f5fca7e64a175ea3cde4d'

def sha(b):
    return hashlib.sha256(b).hexdigest()

def local_json(rel):
    return json.loads((ROOT / rel).read_bytes())

h = hashlib.sha256()
with ARCHIVE.open('rb') as stream:
    for block in iter(lambda: stream.read(1024 * 1024), b''):
        h.update(block)
assert ARCHIVE.stat().st_size == 175990210
assert h.hexdigest() == EXPECTED_SHA

run = local_json('raw/run.json')
job, = local_json('raw/jobs.json')['jobs']
artifact, = local_json('raw/artifacts.json')['artifacts']
assert (run['id'], run['run_attempt'], run['head_sha'], run['conclusion']) == (
    51710120308, 1, '610664faf1a96c5e58dd00edeb7948e84a16180d', 'failure')
assert (job['id'], job['run_id'], job['conclusion']) == (159852027151, 51710120308, 'failure')
assert artifact['id'] == 17819127001
assert artifact['size_in_bytes'] == ARCHIVE.stat().st_size
assert artifact['digest'] == 'sha256:' + EXPECTED_SHA
assert artifact['workflow_run']['id'] == run['id']

receipt_pins = {}
with zipfile.ZipFile(ARCHIVE) as z:
    infos = z.infolist()
    names = [x.filename for x in infos]
    assert len(names) == len(set(names)) == 8359
    for info in infos:
        p = PurePosixPath(info.filename)
        assert not p.is_absolute() and '..' not in p.parts and '\\' not in info.filename
        assert not info.is_dir()
        assert not stat.S_ISLNK(info.external_attr >> 16)

    def read(rel):
        b = z.read(rel)
        retained = ROOT / 'exact_members' / rel
        if retained.exists():
            assert b == retained.read_bytes(), rel
        receipt_pins[rel] = {'sha256': sha(b), 'bytes': len(b)}
        return b

    def read_json(rel):
        return json.loads(read(rel))

    report = read_json('round_0001/verification.json')
    log = read('processes/official_verify/output.log').decode()
    exit_receipt = read_json('processes/official_verify/exit_receipt.json')
    assert read('round_0001/verification_exit.json') == read('processes/official_verify/exit_receipt.json')
    source = read_json('round_0001/source_receipt.json')
    bootstrap = read_json('BOOTSTRAP.json')
    failure = read_json('FAILURE.json')
    before = read_json('ORIGINAL_ARTIFACT_BEFORE.json')
    after = read_json('ORIGINAL_ARTIFACT_AFTER.json')
    imported = read_json('IMPORT_RESTORE.json')
    postcompare = read_json('IMPORT_COMPARE_AFTER.json')
    precompare = read_json('IMPORT_COMPARE_PREFLIGHT.json')
    old_manifest_bytes = read('original/accepted_objects/FILE_MANIFEST.json')
    old_manifest = json.loads(old_manifest_bytes)
    ledger_bytes = read('original/accepted_objects/lean/.lake/kernel-replay-ok.json')
    old_ledger = json.loads(ledger_bytes)

    assert receipt_pins['round_0001/verification.json']['sha256'] == '7e6aad15818faf06ed4e7be2de54644bb0e5162b02487e9615f761678ba7aebd'
    assert receipt_pins['processes/official_verify/output.log']['sha256'] == '56274f5585c0d8f5932d443f791b41a8c03bb24e4a86c3a15801478673cd76c5'
    assert receipt_pins['round_0001/verification_exit.json']['sha256'] == 'a4c5db991be7f5e43e59c2df24bd59177d41263ea77ab34d05e6b466f9fdccf3'
    assert report['status'] == 'failed'
    assert set(report['phases']) == {'rules', 'build'}
    assert report['phases']['rules']['status'] == 'passed'
    assert report['phases']['build']['status'] == 'failed'
    assert report['phases']['build']['returncode'] == 1
    assert 'Stack overflow detected. Aborting.' in log
    assert 'Lean exited with code 134' in log
    assert 'Stack overflow detected. Aborting.' in report['phases']['build']['diagnostic_tail']
    assert exit_receipt['exit_code'] == 1
    assert exit_receipt['termination_reason'] is None
    assert exit_receipt['timed_out'] is False
    assert exit_receipt['full_internal_Lake_output_available'] is False
    assert exit_receipt['log_sha256'] == sha(log.encode())
    assert bootstrap['bootstrap'] == run['head_sha']
    assert report['source_commit'] == exit_receipt['source_commit'] == 'a30a57ff8b17854cd0c854535e568c7664b3062a'

    profile_bytes = (ROOT / 'review_inputs/PROFILE.json').read_bytes()
    profile = json.loads(profile_bytes)
    config_bytes = (ROOT / 'review_inputs/ACTIVATION.json').read_bytes()
    config = json.loads(config_bytes)
    assert sha(config_bytes) == bootstrap['ready_configuration_sha256']
    assert sha(profile_bytes) == config['profile']['sha256']
    assert profile['module_count'] == 4 and profile['endpoint_count'] == 1
    assert set(report['requested_build_modules']) == set(profile['source_modules'])
    assert report['requested_audit_projects'] == ['Full684QuadCut2Pilot129']
    own_sources = {}
    for module, binding in profile['source_modules'].items():
        source_bytes = (ROOT / 'review_inputs' / (binding['path'] + '.txt')).read_bytes()
        assert sha(source_bytes) == binding['sha256'] == report['source_modules_sha256'][module]
        assert len(source_bytes) == binding['bytes']
        own_sources[module] = {'sha256': sha(source_bytes), 'bytes': len(source_bytes)}
    pilot_module = 'P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Pilot129'
    assert own_sources[pilot_module]['sha256'] == '6269ccac30e7fddcb5059033cb83ab74fa4c850028ddea253fa5874db24b0b1c'
    pilot_processes = [p for p in exit_receipt['lean_processes'] if any('Pilot129.lean' in a for a in p['command'])]
    pilot, = pilot_processes
    assert pilot['peak_rss_bytes'] == 3766702080 < exit_receipt['lean_limits']['rss_bytes']
    assert exit_receipt['observed_group_peak_rss_bytes'] == 4046151680

    assert before['files'] == after['files'] and after['unchanged'] is True
    assert len(before['files']) == 8311
    actual_original_names = {n[len('original/'):] for n in names if n.startswith('original/')}
    assert actual_original_names == {row['path'] for row in before['files']}
    upstream_member_bytes = 0
    for row in before['files']:
        n = 'original/' + row['path']
        b = z.read(n)
        assert len(b) == row['bytes'] and sha(b) == row['sha256'], n
        assert stat.S_IMODE(z.getinfo(n).external_attr >> 16) == row['mode'], n
        upstream_member_bytes += len(b)

    assert sha(old_manifest_bytes) == imported['original_manifest_sha256'] == '5094b11fa7bb001ef10308352d12ecd3a42e2e81ef4eca21dbd3b79fb5a5d6b4'
    assert sha(ledger_bytes) == imported['ledger_sha256'] == '9bde41359186a33b68ba3c8cc2d027b2073a9418aa3f040f9209828fd4f36084'
    assert old_ledger == imported['ledger'] and len(old_ledger) == 237
    closure = {x['module']: x for x in old_manifest['P196_import_closure']}
    assert len(closure) == len(imported['preserved_modules']) == len(imported['keys']) == 345
    assert {k: v['official_replay_key'] for k, v in closure.items()} == imported['keys']
    assert set(imported['required_modules']).issubset(closure)
    assert len(imported['required_modules']) == 110
    assert imported['ledger_entries_created_or_modified'] is False
    for comparison in [precompare, postcompare]:
        assert comparison['status'] == 'OLD_IMPORT_BYTES_MODES_AND_KEYS_UNCHANGED'
        assert comparison['old_import_modules'] == 345
        assert comparison['old_ledger_entries'] == 237
        assert comparison['new_ledger_modules'] == []
    assert postcompare['after_official_verification'] is True
    assert not any(n.startswith('accepted_objects/') for n in names)
    assert not any(n == 'ACCEPTANCE.json' for n in names)

result = {
    'status': 'PASS_INDEPENDENT_ORIGINAL_FAILURE_BYTE_REVIEW',
    'run_id': run['id'], 'attempt': 1, 'job_id': job['id'],
    'bootstrap': run['head_sha'], 'artifact_id': artifact['id'],
    'prepared_source': report['source_commit'], 'prepared_tree': report['source_tree_sha256'],
    'archive': {'bytes': ARCHIVE.stat().st_size, 'sha256': h.hexdigest(), 'members': len(names)},
    'actual_result': {'official_exit': 1, 'lean_exit': 134, 'diagnostic': 'Stack overflow detected. Aborting.',
        'official_elapsed_seconds': exit_receipt['elapsed_seconds'],
        'pilot_observed_wall_seconds': pilot['observed_wall_seconds'],
        'pilot_peak_rss_bytes': pilot['peak_rss_bytes'],
        'observed_group_peak_rss_bytes': exit_receipt['observed_group_peak_rss_bytes'],
        'termination_reason': None, 'timed_out': False,
        'official_kernel_replay_reached': False, 'official_endpoint_axiom_audit_reached': False,
        'new_selected_acceptance': False, 'new_export_present': False},
    'source_scope': {'requested_modules': report['requested_build_modules'], 'project': report['requested_audit_projects'],
        'own_sources': own_sources, 'endpoint_count': 1,
        'three_data_modules_reported_built': True, 'their_official_acceptance_claimed': False},
    'preservation': {'original_member_count': 8311, 'original_member_bytes_hashed': upstream_member_bytes,
        'all_original_embedded_bytes_modes_match_before_and_after_inventories': True,
        'original_import_modules': 345, 'required_import_modules': 110, 'old_ledger_entries': 237,
        'old_raw_ledger_sha256': sha(ledger_bytes), 'new_ledger_modules': [],
        'exact_restoration_keys_match_original345_manifest': True,
        'actual_controller_postcompare_receipt_authenticated': True},
    'receipt_pins': receipt_pins,
    'limits': ['The original log does not identify the failing private leaf or join.',
        'Internal full Lake output is explicitly unavailable; no missing output was reconstructed.',
        'Lake cached Replayed messages are not a fresh official kernel-replay acceptance.',
        'Historical live workspace preservation is established through the authentic before/after and postcompare receipts; no new runtime check was run.'],
    'review_actions': {'original_archive_read_only': True, 'retained_code_executed': False,
        'new_artifact_acquisition': False, 'lean_or_native_execution': False, 'remote_ref_action': False,
        'source_repair_or_identical_retry_authorized': False},
    'P196_resolved': False,
}
OUT.mkdir(parents=True, exist_ok=True)
body = json.dumps(result, indent=2, sort_keys=True) + '\n'
(OUT / 'INDEPENDENT_FAILURE_REVIEW.json').write_text(body)
print(json.dumps({'status': result['status'], 'review_sha256': sha(body.encode()), 'review_bytes': len(body.encode()),
    'archive_sha256': h.hexdigest(), 'upstream_members': 8311, 'old_modules': 345, 'old_ledger_entries': 237,
    'official_exit': 1, 'lean_exit': 134, 'retained_code_executed': False}))
