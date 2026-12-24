#!/usr/bin/env python3
"""Bounded byte-only test of the new padded reader against the actual accepted ZIP.

The four earlier components are only seeded from their pinned carrier bytes here.
Their unchanged reader is exercised by the released workflow, not by this scoped test.
No network, native process, proof recompilation, replay, or new acceptance occurs.
"""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import sys

BASE = Path('/dev/shm/p196-r70-frontier-build/verification/frontier_adapter')
sys.path.insert(0, str(BASE))
from runner import Gate
from runtime_reuse import digest, require

class NoNativeGate(Gate):
    def run_native(self, *args, **kwargs):
        raise RuntimeError('native execution is forbidden in this byte-only test')
    def api(self, *args, **kwargs):
        raise RuntimeError('network is forbidden in this byte-only test')
    def download(self, *args, **kwargs):
        raise RuntimeError('network is forbidden in this byte-only test')

root = Path('/dev/shm/p196-r70-frontier-validation/padded-intake')
root.mkdir(parents=True, exist_ok=True)
archive = Path('/dev/shm/p196-r70-frontier-inputs/artifact17802281231.zip')
local = root / 'local-inputs.json'
local.write_text(json.dumps({'accepted_padded': str(archive)}, indent=2) + '\n')
args = argparse.Namespace(pins=str(BASE / 'pins-frontier.json'), work=str(root / 'work'),
    output=str(root / 'evidence'), identity_only=True, local_inputs=str(local))
gate = NoNativeGate(args)
gate.preflight()
gate.object_root = gate.work / 'objects'
gate.object_root.mkdir()
gate.restored_sources = {}
seeded = []
with gate.open_zip(archive) as z:
    require(archive.stat().st_size == 2691356 and len(z.infolist()) == 73,
            'original accepted padded carrier size and member count')
    for row in gate.p['accepted_R13']['components'] + gate.p['accepted_generic']['components']:
        module = row['module']
        stem = gate.object_root / Path(*module.split('.'))
        stem.parent.mkdir(parents=True, exist_ok=True)
        for ext, field in [('.lean', 'source'), ('.olean', 'object')]:
            member = 'gate/accepted_component_objects/' + module.replace('.', '/') + ext
            raw = z.read(member)
            require(digest(raw) == row[field + '_sha256'] and len(raw) == row[field + '_bytes'],
                    'exact previously accepted component bytes from actual padded carrier')
            stem.with_suffix(ext).write_bytes(raw)
            if ext == '.lean':
                gate.restored_sources[module] = raw.decode()
        gate.component_object_pins[module] = {
            'source_sha256': row['source_sha256'], 'object_sha256': row['object_sha256']}
        seeded.append({'module': module, 'source_sha256': row['source_sha256'],
            'object_sha256': row['object_sha256'], 'new_native_stages': 0,
            'mode': 'PINNED_ORIGINAL_COMPONENT_BYTES_ONLY'})
gate.restore_padded()
require(gate.report['native_processes_started'] == 0 and not gate.report['steps'],
        'no native execution occurred')
require(len(gate.report['accepted_components']) == 1 and
        set(gate.component_object_pins) == {
            'P196Research13.BDeltaOneFullWord', 'P196Research13.BMiddleProjection',
            'P196Research13.BMiddleActual', 'P196Research70.CanonicalIntervalValue',
            'P196Research70.BMiddlePaddedValue'}, 'exact bounded reader scope')
syntax = []
for path in [BASE / 'runner.py', BASE / 'padded_import.py', BASE / 'component_imports.py'] + sorted(
        (BASE.parent / 'consumer_gate').glob('*.py')):
    ast.parse(path.read_text(), filename=str(path))
    syntax.append({'file': str(path), 'sha256': digest(path.read_bytes())})
gate.report.update(status='PADDED_READER_ACTUAL_CARRIER_BYTE_IDENTITY_PASSED_NO_NATIVE',
    phase='complete', prior_component_seed=seeded, python_ast_parsed=syntax,
    original_proof_rechecked=False, new_mathematical_acceptance=False,
    limitations=['The unchanged prior four-component reader is not reexecuted in this bounded test.',
                 'The production gate separately requires all original component receipts before the new adapter.'])
gate.save()
print(json.dumps({'status': gate.report['status'],
    'receipt': str(gate.output / 'receipt.json'),
    'receipt_sha256': digest((gate.output / 'receipt.json').read_bytes()),
    'padded_object_sha256': gate.component_object_pins['P196Research70.BMiddlePaddedValue']['object_sha256'],
    'native_processes_started': gate.report['native_processes_started']}, indent=2))

