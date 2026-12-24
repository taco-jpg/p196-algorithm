#!/usr/bin/env python3
"""Data-only accepted-input check: no gate constructor/main, network or native execution."""
from datetime import datetime, timezone
from pathlib import Path
import ast
import copy
import hashlib
import json
import os
import socket
import subprocess
import sys
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.dont_write_bytecode = True
import controller


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    started = datetime.now(timezone.utc).isoformat()
    pins = json.loads((ROOT / 'pins.json').read_text())
    calls = []
    artifact_reads = []
    def forbidden(*_args, **_kwargs):
        calls.append('forbidden_network_or_process_call')
        raise AssertionError('Network or native execution is forbidden in this data-only check')
    subprocess.Popen = subprocess.run = subprocess.call = forbidden
    subprocess.check_call = subprocess.check_output = forbidden
    urllib.request.OpenerDirector.open = urllib.request.urlopen = forbidden
    socket.create_connection = socket.socket = forbidden
    os.system = forbidden
    gate = object.__new__(controller.SeparationGate)
    gate.packet = ROOT
    gate.p = pins
    gate.report = {}
    gate.extra_payload = {}
    gate.source_map = {}
    gate.save = lambda: None
    gate.api = gate.download = gate.run_native = gate.restore_runtime = forbidden
    gate.reconstruct_archive = gate.restore_dependencies = gate.verify_targets = forbidden
    names = ['controller.py', 'pins.json', 'reviewed_runner.py', 'runtime_reuse.py', 'lean_source.py',
             'sources/P196/UniformSixRelaxationProbe/ReturnedFifthPhysicalSeparation.lean.txt']
    before = {name: sha(ROOT / name) for name in names}
    ast.parse((ROOT / 'controller.py').read_text())
    assert controller.SeparationGate.run_native is controller.reviewed.Gate.run_native
    assert before['reviewed_runner.py'] == controller.REVIEWED_RUNNER_SHA256
    assert before['runtime_reuse.py'] == 'ddcf8d8518789c86b4e333348c3eaf17576179557ec5aaed8f8648f78939c368'
    assert before['lean_source.py'] == '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
    assert before[names[-1]] == controller.TARGET_SOURCE_SHA256
    assert pins['preparation_hold'] is True and pins['release_reference'] is None
    gate.preflight()
    assert len(gate.dependencies) == 132
    assert len(gate.extra_payload) == 8

    artifact = ROOT.parent / 'accepted_fifth_intake/r58_remaining8_51663476498.zip'
    def local_verified_artifact(label, spec):
        assert label == 'accepted_fifth_dependencies'
        assert spec == pins['pending_fifth_acceptance']['artifact']
        assert artifact.is_file() and not artifact.is_symlink()
        assert artifact.stat().st_size == spec['bytes'] and sha(artifact) == spec['zip_sha256']
        artifact_reads.append({'label': label, 'bytes': artifact.stat().st_size,
                               'sha256': sha(artifact), 'network_download': False})
        return artifact
    gate.download = local_verified_artifact
    gate.validate_fifth_acceptance()
    assert len(gate.dependencies) == 135 and len(gate.archive_members) == 270
    assert len(gate.extra_payload) == 14 and len(gate.source_map) == 7
    assert gate.report['pending_accepted_pairs'] == 0
    reuse = gate.report['accepted_fifth_dependency_reuse']
    assert len(reuse['pairs']) == 3
    assert [row['endpoints'] for row in reuse['pairs']] == [8, 3, 5]
    assert reuse['nested_overall_status'] == 'FAILED'
    assert reuse['outer_status'] == 'ALL_TWO_CONTINUATION_TARGETS_PASSED_WITH_THREE_REUSED_TARGETS'
    assert len(artifact_reads) == 1

    missing = object.__new__(controller.SeparationGate)
    missing.p = copy.deepcopy(pins)
    missing.p['pending_fifth_acceptance']['modules'][0]['accepted_object_sha256'] = None
    missing.report = {}
    missing.save = lambda: None
    try:
        missing.require_pending_bindings()
    except controller.Hold:
        assert missing.report['missing_acceptance_bindings']
    else:
        raise AssertionError('Missing actual object binding did not hold')

    try:
        gate.release_and_dedup()
    except controller.Hold as exc:
        assert 'Preparation-only packet remains held' in str(exc)
        hold = str(exc)
    else:
        raise AssertionError('Preparation hold did not block execution')
    assert not calls
    assert {name: sha(ROOT / name) for name in before} == before
    report = {
        'schema': 'p196-r62-accepted-inputs-data-only-preflight-v1',
        'status': 'ACTUAL_ACCEPTED_INPUTS_VALIDATED_PREPARATION_HOLD_CONFIRMED_NO_NATIVE',
        'started_at_utc': started,
        'finished_at_utc': datetime.now(timezone.utc).isoformat(),
        'checker_source_sha256': sha(Path(__file__)),
        'checked_files': before,
        'original_coherent_pair_pin_rows_verified': 128,
        'original_coherent_archive_objects_downloaded': False,
        'gap_actual_source_object_pairs_decoded_and_verified': 4,
        'fifth_actual_source_object_pairs_and_original_receipts_verified': 3,
        'accepted_dependency_pair_pin_count': 135,
        'actual_three_dependency_receipts_verified': True,
        'complete_restored_135_pair_source_closure_verified': False,
        'local_artifact_substitution': artifact_reads,
        'actual_acceptance_reuse': reuse,
        'missing_binding_fail_closed_confirmed': True,
        'expected_preparation_hold': hold,
        'native_process_controller_inherited_unchanged': True,
        'runtime_helper_and_source_parser_unchanged': True,
        'gate_constructor_calls': 0,
        'gate_main_calls': 0,
        'native_calls': 0,
        'network_calls': 0,
        'runtime_downloads': 0,
        'workflow_launches': 0,
        'new_mathematical_acceptance': False,
        'original_receipts_rewritten': False,
        'source_and_pins_unchanged': True,
        'resource_limits_statically_preserved': pins['resource_limits']}
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
