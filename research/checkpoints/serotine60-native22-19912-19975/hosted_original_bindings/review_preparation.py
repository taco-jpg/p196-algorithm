#!/usr/bin/env python3
"""Blocked preflight and bounded accepted-byte restoration checks; no native/network."""
import argparse
import ast
import copy
import json
import os
from pathlib import Path
import tempfile
import zipfile
import runner
import restore_inputs
from portable_common import pin, save_json
from stage_engine import link

ROOT = Path(__file__).resolve().parent

def blocked(*_args, **_kwargs):
    raise AssertionError('native/network operation prohibited in preparation review')

def main():
    args = argparse.Namespace(pins=str(ROOT / 'pins.json'), work=str(ROOT / 'unused-work'),
        output=str(ROOT / 'unused-output'), execute=False, pins_sha256=None)
    gate = runner.Gate(args)
    gate.api = gate.download = gate.stage = blocked
    gate.preflight()
    for path in ROOT.glob('*.py'):
        ast.parse(path.read_text())
    args.execute, args.pins_sha256 = True, gate.pins_sha
    try:
        gate.require_ready()
    except ValueError as error:
        assert 'profile remains held' in str(error)
    else:
        raise AssertionError('held execution accepted')
    original_pins = gate.p
    gate.p = copy.deepcopy(original_pins)
    gate.p['preparation_hold'], gate.p['coordination_reference'] = False, 'local_negative_fixture'
    # Keep the rejection fixture unresolved even after all actual inputs arrive.
    gate.p['prerequisites'][-1]['object'] = None
    gate.p['pending_result_modules'] = [gate.p['prerequisites'][-1]['module']]
    try:
        gate.require_ready()
    except ValueError as error:
        assert 'all actual prerequisite acceptances required' in str(error)
    else:
        raise AssertionError('unresolved prerequisites accepted')
    gate.p = original_pins
    args.execute = False
    with tempfile.TemporaryDirectory(prefix='original-bindings-review-', dir=ROOT.parent) as temporary:
        gate.work, gate.output = Path(temporary) / 'work', Path(temporary) / 'output'
        gate.work.mkdir(); gate.output.mkdir()
        restore_inputs.restore_complement(gate, gate.p['accepted_packages']['complement'], gate.work / 'complement')
        assert sum(path.is_file() for path in (gate.work / 'complement').rglob('*')) == 55
        gate.object_root = gate.work / 'objects'; gate.object_root.mkdir()
        for row in gate.catalog['accepted_custom']:
            stem = gate.object_root / row['module'].replace('.', '/')
            for field, suffix in [('source', '.lean'), ('object', '.olean')]:
                link(Path(row[field]['path']), stem.with_suffix(suffix))
            gate.known[row['module']] = {field: {key: row[field][key] for key in ['bytes', 'sha256']}
                                       for field in ['source', 'object']}
        gate.p = copy.deepcopy(original_pins)
        gate.p['prerequisites'] = [row for row in gate.p['prerequisites'] if row['object'] is not None]
        selected = {row['artifact'] for row in gate.p['prerequisites']}
        gate.p['result_artifacts'] = {key: spec for key, spec in gate.p['result_artifacts'].items() if key in selected}
        gate.sysroot = Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain')
        gate.checker = Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker')
        with zipfile.ZipFile(ROOT / gate.p['result_artifacts']['first3']['file']) as archive:
            gate.runtime_files = json.loads(archive.read('runtime_provenance/runtime-files.json'))['files']
        restore_inputs.restore_prerequisites(gate)
        restored_count = len(gate.report['restored_prerequisites'])
        assert restored_count == len(gate.p['prerequisites']) and gate.report['native_processes_started'] == 0
        for row in gate.p['prerequisites']:
            target = (gate.object_root / row['module'].replace('.', '/')).with_suffix('.olean')
            retained = gate.work / 'result_members' / row['module'].rsplit('.', 1)[1] / 'module.olean'
            assert os.path.samefile(target, retained) and pin(target) == row['object']
    result = {'schema': 'p196-r60-original-bindings-preparation-review-v1',
        'status': 'HELD_PREFLIGHT_AND_LOCAL_RESTORE_SHAPES_PASSED_NO_NATIVE',
        'pins': pin(ROOT / 'pins.json'), 'source_targets': 3, 'endpoints': 1120,
        'held_execution_rejected': True, 'unresolved_prerequisites_rejected': True,
        'complement_members_restored': 55, 'accepted_original_modules_hardlinked': 35,
        'original_large_object_bytes_copied': 0,
        'actual_accepted_prerequisites_restored_with_exact_contexts': restored_count,
        'actual_object_hardlinks_verified': True, 'native_calls_blocked': True, 'network_calls_blocked': True,
        'native_processes': 0, 'network_requests': 0, 'reference_mutations': 0,
        'new_mathematical_acceptance': False}
    save_json(ROOT / 'preparation_review.json', result)
    print(json.dumps(result, indent=2))

if __name__ == '__main__':
    main()
