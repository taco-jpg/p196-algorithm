#!/usr/bin/env python3
"""In-memory regression for a74's acceptance bug; proof processes are forbidden.

Synthetic records stay in memory. Persisted outputs are ordinary preparation
and Python-validation metadata, never synthetic native gate receipts.
"""
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location('p196_v2_gate_tested', HERE / 'gate.py')
gate = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(gate)
source = (HERE / 'gate.py').read_bytes()
compile(source, str(HERE / 'gate.py'), 'exec')
controller_sha = hashlib.sha256(source).hexdigest()
receipt = Path('/memory-only/attempt/final.json')
seal_path = receipt.parent / 'completion.json'
invocation_path = Path('/memory-only/invocation/final.json')
receipt_sha, seal_sha, object_sha = '1' * 64, '2' * 64, '3' * 64
record = {'schema': gate.SCHEMA, 'stage': 'compile', 'module': gate.MODULE,
          'symbols': [], 'limits': gate.LIMITS, 'controller_sha256': controller_sha,
          'stage_started_monotonic': 0.0, 'stage_deadline_monotonic': 1200.0,
          'completed_monotonic': 110.0, 'object_sha256': object_sha}
seal = dict(record, status='PASS', validation_finished_monotonic=120.0,
            promotion_finished_monotonic=130.0, completed_monotonic=140.0,
            stage_receipt={'path': str(receipt), 'sha256': receipt_sha},
            canonical_object='/memory-only/target.olean', execution_error=None)
observation = {'stage_receipt': {'path': str(receipt), 'sha256': receipt_sha},
               'completion_receipt': {'path': str(seal_path), 'sha256': seal_sha},
               'stage_deadline_monotonic': 1200.0, 'observed_monotonic': 145.0}
passed, rejected = [], []


def case(name, *, change_seal=None, change_observation=None, missing=False,
         persistent=False, invocation_status='FULL_GATE_PASS', expected=True):
    candidate_seal, candidate_observation = copy.deepcopy(seal), copy.deepcopy(observation)
    if change_seal:
        candidate_seal.update(change_seal)
    if change_observation:
        candidate_observation.update(change_observation)
    config = {'target': {'object': '/memory-only/target.olean'},
              '_stage_completions': {} if persistent or missing else {str(receipt): candidate_observation}}
    invocation = {'schema': gate.SCHEMA, 'module': gate.MODULE,
                  'controller_sha256': controller_sha, 'status': invocation_status,
                  'completed_unix': 1.0, 'stage_completions': [candidate_observation]}
    def fake_read(path):
        return invocation if Path(path) == invocation_path else candidate_seal
    def fake_sha(path):
        return {str(receipt): receipt_sha, str(seal_path): seal_sha}.get(str(path), controller_sha)
    with mock.patch.object(gate, 'read', side_effect=fake_read), \
         mock.patch.object(gate, 'sha', side_effect=fake_sha), \
         mock.patch.object(gate, 'regular'), \
         mock.patch.object(Path, 'is_file', return_value=True), \
         mock.patch.object(Path, 'glob', return_value=[invocation_path] if persistent else []):
        try:
            gate.verify_completion(config, receipt, record)
        except gate.GateError:
            accepted = False
        else:
            accepted = True
    assert accepted == expected, (name, accepted, expected)
    (passed if accepted else rejected).append(name)


with mock.patch.object(gate.subprocess, 'Popen', side_effect=AssertionError('Native launch forbidden in Python validation')):
    case('current invocation observed completion')
    case('completed invocation preserves observed completion', persistent=True)
    case('durable observation before next stage', persistent=True, invocation_status='STAGE_COMPLETIONS_OBSERVED')
    case('later failed stage preserves earlier observed success', persistent=True, invocation_status='BLOCKED_OR_FAILED')
    case('observation exactly at deadline', change_observation={'observed_monotonic': 1200.0})
    case('unobserved provisional PASS', missing=True, expected=False)
    case('uncompleted enclosing invocation', persistent=True, invocation_status='REQUESTED_NOT_ACCEPTED', expected=False)
    case('late seal write', change_observation={'observed_monotonic': 1200.001}, expected=False)
    case('late validation', change_seal={'validation_finished_monotonic': 1201.0, 'completed_monotonic': 1202.0}, expected=False)
    case('late promotion', change_seal={'promotion_finished_monotonic': 1201.0, 'completed_monotonic': 1202.0}, expected=False)
    case('failed finalization', change_seal={'status': 'FAILED_OR_INCOMPLETE'}, expected=False)
    case('seal for different provisional receipt', change_seal={'stage_receipt': {'path': str(receipt), 'sha256': '9' * 64}}, expected=False)
    case('observation for different seal', change_observation={'completion_receipt': {'path': str(seal_path), 'sha256': '9' * 64}}, expected=False)
    case('nonfinite completion observation', change_observation={'observed_monotonic': float('inf')}, expected=False)
    plan, config, inputs = gate.prepare()

assert config is not None and inputs['input_pair_count'] == 155
assert plan['assembly_verification']['endpoint_count'] == 31
assert not Path(config['target']['object']).exists()
assert plan['native_processes_launched'] == 0
report = {'status': 'PYTHON_ONLY_FINALIZATION_REGRESSION_PASS',
          'controller_sha256': controller_sha, 'module': gate.MODULE,
          'valid_cases': passed, 'rejected_cases': rejected,
          'syntax_check': 'PASS', 'preparation_with_Popen_blocked': 'PASS',
          'prepared_sha256': hashlib.sha256((HERE / 'prepared.json').read_bytes()).hexdigest(),
          'source_sha256': gate.SOURCE_SHA, 'input_manifest_sha256': gate.INPUT_SHA,
          'assembly_sha256': gate.ASSEMBLY_SHA, 'endpoint_manifest_sha256': gate.ENDPOINTS_SHA,
          'input_pair_count': 155, 'endpoint_count': 31, 'native_processes_launched': 0,
          'no_synthetic_native_receipts_written': True, 'target_object_exists': False,
          'slot_assigned': False, 'slot_claimed': False, 'blockers': plan['blockers'],
          'historical_preflight': str(HERE / 'history/a74db876-review-blocked/python_preflight.json')}
(HERE / 'python_preflight.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({'status': report['status'], 'valid_cases': len(passed),
                  'rejected_cases': len(rejected), 'controller_sha256': controller_sha,
                  'prepared_sha256': report['prepared_sha256'], 'blockers': plan['blockers']}))
