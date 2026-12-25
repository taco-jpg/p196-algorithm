import hashlib
import json
import pathlib
import zipfile
import sys

ROOT = pathlib.Path('/workspace/scratch/ffba608bf883/provenance/completion26_root_terminal')
SOURCE = pathlib.Path('/tmp/p196_completion26_source_preparation/frozen')
ZIP = pathlib.Path(sys.argv[1])
def sha(b):
    return hashlib.sha256(b).hexdigest()
def relative(p):
    return p.split('/p196_exact380_completion26/', 1)[1]

assert ZIP.stat().st_size == 275462570
with ZIP.open('rb') as f:
    assert hashlib.file_digest(f, 'sha256').hexdigest() == '7a7ce9998893df61c511721ef9e531fbd815ccd9e0b836e7cdd63fcbb7ec7ba0'
receipts_list = json.loads((ROOT / 'original_full_receipts.json').read_text())
payload = {'gate': (ROOT / 'original_gate.json').read_text(), 'receipts': {r['path']: {'raw': r['raw'], 'sha256': r['sha256'], 'data': r['json']} for r in receipts_list}}
gate = json.loads(payload['gate'])
assert sha(payload['gate'].encode()) == '7d20425ad35742cf1f990803b6a54194e5914cf2979e01cae7f07eec9f46458a'
manifest_raw = (SOURCE / 'manifest.json').read_bytes()
assert sha(manifest_raw) == 'fc33d29aeb0463d512b9a7e66a254ebbb6741a7f54e890cbc1c672d65bad0d52'
manifest = json.loads(manifest_raw)
targets = {x['module']: x for x in manifest['targets']}
core_raw = (SOURCE / 'accepted380_core.json').read_bytes()
assert sha(core_raw) == '3d39aef31df20505ba879c4b504e8d421c7d514a53d31cc36cb579a1e9ac797b'
old = json.loads(core_raw)['pairs']
assert len(old) == len({x['module'] for x in old}) == 380
assert gate['requested_new_modules'] == [x['module'] for x in manifest['targets']]
assert gate['requested_endpoint_audits'] == 49
assert gate['accepted_dependency_compilations_in_this_gate'] == 0
assert gate['accepted_dependency_replays'] == 0
assert gate['accepted_object_pairs_unchanged'] == 380
assert gate['new_objects_checked'] == 14
assert gate['endpoint_audits_checked'] == 24
assert gate['status'] == 'FAILED_INDIVIDUAL_RESULTS_PRESERVED'
assert gate['p196_decided'] is False
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
checks, additions, failed, blocked = [], [], [], []

with zipfile.ZipFile(ZIP) as z:
    names = z.namelist()
    assert len(names) == len(set(names)) == __ZIP_MEMBERS__
    assert all(not n.startswith('/') and '..' not in pathlib.PurePosixPath(n).parts for n in names)
    # Every full original job-log receipt is matched byte for byte.
    assert len(payload['receipts']) == 25
    for path, item in payload['receipts'].items():
        data = z.read(path)
        assert data == item['raw'].encode(), path
        assert sha(data) == item['sha256'], path
    intake = payload['receipts']['intake.json']['data']
    assert intake['reused_pair_count'] == 380
    assert intake['accepted_source_compilations'] == intake['accepted_object_replays'] == 0
    assert intake['status'] == 'EXACT380_REUSED_ZERO_PROOF_EXECUTION'
    assert sha(z.read('intake.json')) == gate['intake_receipt_sha256']
    assert z.read('evidence/accepted380_core.json') == core_raw
    assert sha(z.read('plan.json')) == gate['plan_sha256']
    for row in old:
        base = 'lean/' + row['module'].replace('.', '/')
        assert sha(z.read(base + '.lean')) == row['source_sha256'], row['module']
        assert sha(z.read(base + '.olean')) == row['object_sha256'], row['module']
    for row in gate['targets']:
        name = row['module']
        frozen = targets[name]
        assert row['source_sha256'] == frozen['source_sha256']
        source = (SOURCE / frozen['source_path']).read_bytes()
        assert len(source) == frozen['source_utf8_bytes']
        assert sha(source) == row['source_sha256']
        assert z.read('lean/' + frozen['target_source_path']) == source
        assert row['endpoints'] == frozen['endpoints']
        if row['status'] == 'BLOCKED_MISSING_ACCEPTED_IMPORTS':
            assert row['missing_imports']
            blocked.append(name)
            continue
        receipt_path = relative(row['builder_receipt'])
        receipt_raw = z.read(receipt_path)
        assert sha(receipt_raw) == row['builder_receipt_sha256']
        receipt = json.loads(receipt_raw)
        assert receipt['source_sha256'] == row['source_sha256']
        assert receipt['source_unchanged'] is True
        assert z.read(relative(receipt['source_snapshot'])) == source
        assert receipt['lean_sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
        assert receipt['checker_sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
        for step in receipt['steps']:
            assert sha(z.read(relative(step['log']))) == step['log_sha256']
        if row['status'] == 'FAILED_NOT_ACCEPTED':
            assert receipt['passed'] is False
            assert receipt['steps'][0]['exit_code'] != 0
            failed.append(name)
            continue
        assert row['status'] == 'PASSED'
        assert receipt['passed'] is receipt['axiom_audit_passed'] is True
        assert [x['name'] for x in receipt['steps']] == ['compile', 'official_kernel_replay']
        assert all(x['exit_code'] == 0 for x in receipt['steps'])
        assert receipt['steps'][0]['command'][1] == '-j1'
        assert receipt['steps'][1]['command'][1] == name
        obj = z.read('lean/' + name.replace('.', '/') + '.olean')
        assert sha(obj) == row['object_sha256'] == receipt['olean_sha256']
        assert set(receipt['axioms']) == set(frozen['endpoints'])
        assert all(set(a) <= allowed for a in receipt['axioms'].values())
        audit = row['imported_endpoint_audit']
        assert audit['exit_code'] == 0 and audit['error_class'] is None
        assert sha(z.read(relative(audit['log']))) == audit['log_sha256']
        assert set(row['imported_endpoint_axioms']) == set(frozen['endpoints'])
        assert all(set(a) <= allowed for a in row['imported_endpoint_axioms'].values())
        audit_source = 'import ' + name + '\n' + ''.join('#print axioms ' + e + '\n' for e in frozen['endpoints'])
        assert z.read(relative(audit['command'][-1])).decode() == audit_source
        additions.append({'module': name, 'source_sha256': row['source_sha256'],
            'object_sha256': row['object_sha256'], 'imports': frozen['imports']})
        checks.append({'module': name, 'receipt_sha256': row['builder_receipt_sha256'],
            'endpoints': frozen['endpoints'], 'compile_exit': 0,
            'official_replay_exit': 0, 'imported_axiom_audit_exit': 0})

assert failed == gate['failed_modules'] and blocked == gate['blocked_modules']
assert len(checks) == 14 and sum(len(x['endpoints']) for x in checks) == 24
expected = old + additions
assert len(expected) == len({x['module'] for x in expected}) == 394
(ROOT / 'accepted394_expected_pairs.json').write_text(json.dumps(expected, indent=2, sort_keys=True) + '\n')
(ROOT / 'root_receipt_checks.json').write_text(json.dumps(checks, indent=2, sort_keys=True) + '\n')
report = {'schema': 'p196-completion26-root-original-evidence-review/v1',
    'status': 'PASS_FOURTEEN_INDIVIDUAL_RESULTS_ONLY', 'original_run': 51719063285,
    'original_job': 159881058905, 'original_artifact': 17822782833,
    'original_artifact_sha256': '7a7ce9998893df61c511721ef9e531fbd815ccd9e0b836e7cdd63fcbb7ec7ba0',
    'gate_sha256': '7d20425ad35742cf1f990803b6a54194e5914cf2979e01cae7f07eec9f46458a',
    'original_receipts_byte_matched': 25, 'all_prior_source_object_pairs_byte_hashed': 380,
    'new_source_object_pairs_byte_hashed': 14, 'new_endpoint_axiom_audits': 24,
    'source_statements_bound_to_reviewed_frozen_hashes': True,
    'audit_source_is_imported_axiom_inventory_not_a_separate_type_equivalence_theorem': True,
    'failed': failed, 'blocked': blocked, 'accepted_union': 394,
    'local_compiler_calls': 0, 'local_official_checker_calls': 0,
    'artifact_downloads_in_this_review': 0, 'accepted_objects_written': 0,
    'original_whole_gate_passed': False, 'p196_decided': False}
(ROOT / 'root_review.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps(report, sort_keys=True))
