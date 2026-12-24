#!/usr/bin/env python3
"""Check the held adapter using Python only; never call its constructor/main."""
from datetime import datetime, timezone
from pathlib import Path
import ast
import hashlib
import json
import subprocess
import sys
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import controller


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    started = datetime.now(timezone.utc).isoformat()
    pins = json.loads((ROOT / 'pins.json').read_text())
    calls = []
    def forbidden(*_args, **_kwargs):
        calls.append('forbidden_network_or_process_call')
        raise AssertionError('Network or process execution is forbidden in this preparation check')
    subprocess.Popen = forbidden
    subprocess.run = forbidden
    urllib.request.OpenerDirector.open = forbidden
    gate = object.__new__(controller.SeparationGate)
    gate.packet = ROOT
    gate.p = pins
    gate.report = {}
    gate.extra_payload = {}
    gate.source_map = {}
    gate.save = lambda: None
    gate.api = gate.download = gate.run_native = gate.restore_runtime = forbidden
    before = {'controller.py': sha(ROOT / 'controller.py'), 'pins.json': sha(ROOT / 'pins.json')}
    ast.parse((ROOT / 'controller.py').read_text())
    assert controller.SeparationGate.run_native is controller.reviewed.Gate.run_native
    assert sha(ROOT / 'reviewed_runner.py') == controller.REVIEWED_RUNNER_SHA256
    assert sha(ROOT / 'runtime_reuse.py') == 'ddcf8d8518789c86b4e333348c3eaf17576179557ec5aaed8f8648f78939c368'
    assert sha(ROOT / 'lean_source.py') == '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
    try:
        gate.preflight()
    except controller.Hold as exc:
        assert 'Three accepted dependency' in str(exc)
        assert not calls and len(gate.dependencies) == 132
        assert pins['pending_fifth_acceptance']['artifact'] is None
        assert all(row['accepted_source_sha256'] is None and row['accepted_object_sha256'] is None
                   for row in pins['pending_fifth_acceptance']['modules'])
        assert {name: sha(ROOT / name) for name in before} == before
        report = {
            'schema': 'p196-r62-source-only-preflight-check-v1',
            'status': 'EXPECTED_MISSING_ACCEPTANCE_HOLD_CONFIRMED',
            'started_at_utc': started,
            'finished_at_utc': datetime.now(timezone.utc).isoformat(),
            'checker_source_sha256': sha(Path(__file__)),
            'checked_files': before,
            'expected_hold': str(exc),
            'missing_acceptance_fields': gate.report['missing_acceptance_bindings'],
            'original_coherent_pair_pin_rows_verified': 128,
            'original_coherent_archive_objects_downloaded': False,
            'gap_actual_source_object_pairs_decoded_and_verified': 4,
            'future_full_135_pair_closure_verified': False,
            'native_process_controller_inherited_unchanged': True,
            'runtime_helper_and_source_parser_unchanged': True,
            'gate_constructor_calls': 0,
            'gate_main_calls': 0,
            'native_calls': 0,
            'network_calls': 0,
            'runtime_downloads': 0,
            'workflow_launches': 0,
            'new_mathematical_acceptance': False,
            'source_and_pins_unchanged': True,
            'resource_limits_statically_preserved': pins['resource_limits']}
        path = ROOT / 'reviews/preflight_receipt.json'
        path.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
        log = 'PASS: local source/evidence checks reached the expected missing-three acceptance hold.\n'
        log += '128 original pair pin rows checked; 4 Gap source/object payloads checked.\n'
        log += 'Network calls: 0; native calls: 0; gate constructor/main calls: 0.\n'
        (ROOT / 'reviews/preflight.log').write_text(log)
        print(log, end='')
        print('Receipt SHA256: ' + sha(path))
        return
    raise AssertionError('Missing accepted dependency evidence did not hold the consumer')


if __name__ == '__main__':
    main()
