#!/usr/bin/env python3
"""Construct the new gate around the literal accepted execution block."""
import hashlib
import json
import argparse
from pathlib import Path

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--inputs', type=Path, default=Path('/workspace/scratch/ab208c869d0b/root_actual20_frozen_inputs'))
FROZEN = parser.parse_args().inputs
baseline = (FROZEN / 'helpers/physical_four_gate.py').read_text()
start = baseline.index('    output = args.output.absolute()\n')
tail = baseline[start:]
recipes = []


def replace(old, new):
    global tail
    assert tail.count(old) == 1, (old[:80], tail.count(old))
    offset = tail.index(old)
    recipes.append({'offset_before': offset, 'before': old, 'after': new})
    tail = tail[:offset] + new + tail[offset + len(old):]


replace('    h.require(not output.exists(), "Each attempt needs a fresh output directory")\n',
        '    h.require(not output.exists() and not any(p.is_symlink() for p in [output, *output.parents]),\n'
        '              "Each attempt needs a fresh ordinary output directory")\n')
replace('        h.save(output / "control.json", control)\n',
        '        h.install(output / "control.json", control_raw)\n'
        '        snapshots[str(output / "control.json")] = args.expected_control\n')
replace('                "native_processes": 0, "accepted_modules": [],\n',
        '                "native_processes": 0, "accepted_modules": [], "scope": binding.SCOPE,\n'
        '                "old_native_stages": 0, "new_acceptance": False,\n')
replace('                "original_source_commit": row["original_source_commit"],\n'
        '                "original_source_packet_blob": row["source_origin"]["packet_blob"],\n'
        '                "independent_source_review_blob": row["source_origin"]["review_blob"],\n'
        '                "independent_source_review_blobs": row["source_origin"]["review_blobs"],\n',
        '                "original_source_authority": row["source_origin"],\n'
        '                "canonical_source": row["canonical_source"],\n'
        '                "source_plan": binding.PLAN_PIN, "accepted_inputs": binding.OLD_PIN,\n')
replace('        h.require(h.NATIVE_PROCESSES == 9, "Exactly nine new native proof stages required")\n',
        '        h.require(h.NATIVE_PROCESSES == 60, "Exactly sixty new native proof stages required")\n')
replace('            "status": "THREE_MODULES_SIX_ENDPOINTS_PASS",\n',
        '            "status": "TWENTY_MODULES_TWENTYTWO_ENDPOINTS_PASS",\n')
replace('            "scope": "Three new reviewed suffix modules, six complete endpoint audits and nine new stages. Exact original Foundation, QNine, Inlet and Root-admitted MirroredNext are copied with zero old native. The original Physical4 four-module/full8 mixed outcome and exact prefix context remain explicit.",\n',
        '            "scope": binding.SCOPE, "old_native_stages": 0,\n'
        '            "original_intake": "Root-exclusive one ZIP artifact; no console binary export",\n')
replace('        print(json.dumps({"status": "THREE_MODULES_SIX_ENDPOINTS_PASS", "native_processes": 9}))\n',
        '        print(json.dumps({"status": "TWENTY_MODULES_TWENTYTWO_ENDPOINTS_PASS", "native_processes": 60}))\n')
replace('            "scope": "Only separately completed module results retain acceptance",\n',
        '            "scope": "Only separately completed three-stage module results form the completed prefix; Root admission remains separate",\n'
        '            "new_order": MODULES, "old_native_stages": 0,\n'
        '            "uncompleted_modules": MODULES[len(accepted):],\n')
head = (HERE / 'src/actual_paired_gate.head.py').read_text()
current = head + tail
native_start = '            records.append(h.run_stage("compile",\n'
native_end = '            axioms = h.parse_axioms('
native_before = baseline[baseline.index(native_start):baseline.index(native_end)]
native_after = current[current.index(native_start):current.index(native_end)]
assert len(native_before.encode()) == 686 and native_before == native_after
inverse = tail
for recipe in reversed(recipes):
    offset = recipe['offset_before']
    assert inverse[offset:offset + len(recipe['after'])] == recipe['after']
    inverse = inverse[:offset] + recipe['before'] + inverse[offset + len(recipe['after']):]
assert inverse == baseline[start:]
(HERE / 'src/actual_paired_gate.py').write_text(current)
(HERE / 'reports/DRIVER_DERIVATION.json').write_text(json.dumps({
    'schema': 'p196-actual20-execution-block-derivation-v1',
    'baseline_git_blob': '68cc2b4a6ad6852a07b2bd92aaa3003b57d7cb1b',
    'baseline_sha256': hashlib.sha256(baseline.encode()).hexdigest(),
    'retained_tail_start': start, 'exact_inverse': True,
    'native_block_bytes': 686, 'native_block_sha256': hashlib.sha256(native_before.encode()).hexdigest(),
    'unchanged_native_block': True, 'tail_recipes': recipes,
    'new_validation_head': 'src/actual_paired_gate.head.py',
    'qualification': 'The validation head is newly authored for the frozen Root inventory. Only the recorded inherited execution tail has an inverse recipe; no claim that the entire driver is an unchanged old controller.',
    'native_processes': 0,
}, indent=2) + '\n')
print(json.dumps({'driver_bytes': len(current.encode()), 'tail_recipes': len(recipes), 'native_block_bytes': 686, 'native_processes': 0}))
