#!/usr/bin/env python3
"""Prepare original-b00 intake pins from the original failed native10 packet."""
from pathlib import Path
import difflib
import hashlib
import json
import os

N = Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
OUT = N / 'tooling/native10_passed_prefix_intake_v1'
REC = N / 'recovery/hosted_native10_51700350288'
GATE = REC / 'original_output/history/e8-native-0010-51700350288'
PACKET = REC / 'original_output/result_packet'
PARENT = N / 'intakes/native516'

def digest(data):
    return hashlib.sha256(data).hexdigest()

def pinned(path, expected=None):
    data = path.read_bytes()
    actual = digest(data)
    if expected is not None:
        assert actual == expected, (str(path), actual, expected)
    return data, {'path': str(path), 'sha256': actual, 'bytes': len(data)}

def write(path, data):
    with path.open('xb') as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    return {'path': str(path), 'sha256': digest(data), 'bytes': len(data)}

def encoded(data):
    return (json.dumps(data, indent=2, ensure_ascii=False) + '\n').encode()

assert __debug__ and not OUT.exists()
OUT.mkdir()
baseline_bytes, baseline_pin = pinned(PARENT / 'source_pins.json', 'ec849aabd1eeef05340178c89dc7ed0b8e1377136042071fad1f757a9dd47d60')
baseline = json.loads(baseline_bytes)
transport_bytes, transport_pin = pinned(PACKET / 'transport_artifact.json')
transport = json.loads(transport_bytes)
master_bytes, master_pin = pinned(GATE / 'execution.json', 'c90d510cfc54c244e3a36908902c0cf62e638ce382e589be83452e1cae2ea57a')
master = json.loads(master_bytes)
manifest_bytes, manifest_pin = pinned(GATE / 'artifact_files.json', 'c1faa0e4db3cc30610ef12356cc772049af81db7480224e348167a1b891aed7e')
manifest = json.loads(manifest_bytes)
assert len(manifest) == transport['gate_manifest_entries'] == 2454
assert master['status'] == master['proof_gate_status'] == transport['master_status'] == 'failed'
assert len(master['completed_targets']) == len(transport['accepted_targets']) == 99
assert transport['accepted_target_order'] == master['completed_targets']
assert transport['accepted_pair_count'] == transport['baseline_pair_count'] + len(master['completed_targets']) == 615
assert transport['baseline_pair_count'] == 516
assert transport['baseline_source_plan_sha256'] == baseline_pin['sha256']
parent_receipt, parent_receipt_pin = pinned(PARENT / 'intake_receipt.json', transport['baseline_intake_receipt_sha256'])
parent_modules, parent_modules_pin = pinned(PARENT / 'modules.json', transport['baseline_modules_sha256'])
assert json.loads(parent_receipt)['pairs'] == len(json.loads(parent_modules)) == 516
frozen_bytes, frozen_pin = pinned(GATE / 'source_pins.json', transport['source_plan_sha256'])
frozen = json.loads(frozen_bytes)
assert frozen['target_order'][:99] == master['completed_targets']
assert len(frozen['target_order']) == 102
bindings = {}
for name in master['completed_targets']:
    target = master['targets'][name]
    assert target['status'] == 'passed'
    expected = transport['accepted_targets'][name]
    assert target['source_sha256'] == expected['source_sha256']
    assert target['object_sha256'] == expected['object_sha256']
    bindings[name] = expected
assert not any(name in bindings for name in frozen['target_order'][99:])
zip_bytes, zip_pin = pinned(PACKET / 'native_result.zip', transport['sha256'])
assert len(zip_bytes) == transport['bytes'] == 17810890
del zip_bytes
plan = dict(baseline)
plan['status'] = 'ORIGINAL_FAILED_NATIVE10_COMPLETE_PASSED_PREFIX_INPUT_PLAN'
plan['transport_artifact'] = transport
assert set(plan) == set(baseline)
assert {k: v for k, v in plan.items() if k not in ('status', 'transport_artifact')} == {
    k: v for k, v in baseline.items() if k not in ('status', 'transport_artifact')}
for path_key, hash_key in [('intake_path', 'intake_sha256'), ('legacy_intake_path', 'legacy_intake_sha256'), ('utility_path', 'utility_sha256')]:
    pinned(N / 'repo' / plan[path_key], plan[hash_key])
plan_bytes = encoded(plan)
plan_pin = write(OUT / 'source_pins.json', plan_bytes)
write(OUT / 'original_transport_artifact.json', transport_bytes)
write(OUT / 'TARGET_RECEIPT_BINDINGS.json', encoded(bindings))
write(OUT / 'native516_to_native10_prefix.diff', ''.join(difflib.unified_diff(
    baseline_bytes.decode().splitlines(keepends=True), plan_bytes.decode().splitlines(keepends=True),
    fromfile='actual516/source_pins.json', tofile='native10_passed_prefix/source_pins.json')).encode())
command = ['python3', plan['intake_path'], '--artifact', str(PACKET / 'native_result.zip'),
           '--out', str(N / 'intakes/native10_passed_prefix'), '--pins', str(OUT / 'source_pins.json'),
           '--pins-sha256', plan_pin['sha256'], '--parent-intake', str(PARENT)]
planned = {'command': command, 'cwd': str(N / 'repo'), 'status': 'NOT_INVOKED_SPACE_PREFLIGHT_PENDING',
           'expected_pairs_if_original_intake_passes': 615, 'actual_accepted_pairs_unchanged': 516}
write(OUT / 'PLANNED_INVOCATION.json', encoded(planned))
record = {'schema': 'e8-original-native10-passed-prefix-intake-preparation-v1',
          'status': 'SOURCE_PLAN_PREPARED_NO_INTAKE_EXECUTED', 'source_plan': plan_pin,
          'baseline_plan': baseline_pin, 'original_transport': transport_pin,
          'original_master': master_pin, 'original_gate_manifest': manifest_pin,
          'original_frozen_plan': frozen_pin, 'original_zip': zip_pin,
          'actual_parent_receipt': parent_receipt_pin, 'actual_parent_modules': parent_modules_pin,
          'changes': ['status', 'transport_artifact'], 'all_other_plan_fields_identical': True,
          'reported_completed_targets': 99, 'reported_failed_target': frozen['target_order'][99],
          'blocked_targets': frozen['target_order'][100:],
          'proposed_pairs_pending_original_intake': 615, 'actual_accepted_pairs': 516,
          'intake_proof_checker_graph_or_download_calls': 0,
          'acceptance_boundary': 'Only original b00 may accept this complete prefix; no acceptance is inferred from preparation.'}
record_pin = write(OUT / 'PREPARATION_RECORD.json', encoded(record))
print(json.dumps({'source_plan': plan_pin, 'preparation_record': record_pin, 'status': record['status']}, indent=2))
