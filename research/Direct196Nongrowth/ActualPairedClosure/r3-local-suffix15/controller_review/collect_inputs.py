#!/usr/bin/env python3
"""Read existing R3 data; never execute a proof process or acquire an original."""
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
BASE = Path('/workspace/scratch/ab208c869d0b/research_cache')
R3 = BASE / 'actual20_r3_local/build_v1'
R2 = BASE / 'actual20_r2_local/build_v1'
OUT = BASE / 'actual20_r3_independent_review'

def raw_pin(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def read_file(path):
    assert path.is_file() and not any(p.is_symlink() for p in [path, *path.parents]), str(path)
    return path.read_bytes()

def dumps(obj):
    return json.dumps(obj, indent=2, ensure_ascii=False) + '\n'

def directory(path):
    rows = {}
    for p in sorted(path.rglob('*')):
        assert not p.is_symlink(), str(p)
        if p.is_file():
            name = p.relative_to(path).as_posix()
            raw = read_file(p)
            row = raw_pin(raw)
            if p.suffix not in {'.olean', '.trace'}:
                row['content'] = raw.decode('utf-8')
            else:
                row['body_omitted_from_text_replay'] = True
                row['actual_read_only_bytes_hashed'] = True
            rows[name] = row
    return rows

def block_process(event, args):
    if event in {'subprocess.Popen', 'os.system', 'os.exec', 'os.posix_spawn', 'socket.connect', 'socket.getaddrinfo'}:
        raise RuntimeError('External process/network prohibited by review: ' + event)

sys.addaudithook(block_process)
OUT.mkdir(parents=True, exist_ok=True)
data = {
    'schema': 'p196-actual20-r3-independent-gate-inputs-v1',
    'current_payload': directory(R3 / 'payload'),
    'current_packet': directory(R3 / 'packet'),
    'baseline_payload': directory(R2 / 'payload'),
    'assembly': {},
    'current_history': directory(R3 / 'history'),
    'author_history': {},
    'authorities': {},
    'runtime_actual_readbacks': {},
    'original_observation': {'current_attempt_directory_absent': not (R3 / 'native-attempt-1').exists()},
}
for name in ['CONTROLLER_DELTA.json', 'LOCAL_PREPARATION_REPORT.json', 'NEGATIVE_VALIDATION.json',
             'PREPARATION_RECEIPT.json', 'PREPARED_CONTROL.json', 'ROOT_NATIVE_HANDOFF.json']:
    data['assembly'][name] = read_file(R3 / name).decode()
data['assembly']['original_control.json'] = read_file(R2 / 'packet/control.json').decode()
data['assembly']['preflight_result.json'] = read_file(R3 / 'preflight/result.json').decode()
for path in sorted((R3.parent / 'author_history').rglob('*')):
    if path.is_file():
        data['author_history'][path.relative_to(R3.parent / 'author_history').as_posix()] = read_file(path).decode()
for name, path in {
    'prior_gate_review': BASE / 'actual20_r2_independent_review/REVIEW.json',
    'source_review': BASE / 'actual20_r3_source_review/REVIEW.json',
    'source_packet': BASE / 'actual20_r3_source_review/SOURCE_PACKET.json',
    'source_owner_readbacks': BASE / 'actual20_r3_source_review/OWNER_READBACKS.json',
    'prefix_review': BASE / 'actual20_r2_prefix5_review/REVIEW.json',
}.items():
    data['authorities'][name] = read_file(path).decode()
for name, path in {
    'compiler': '/workspace/scratch/ab208c869d0b/runtime_recovery/runtime36/lean4/bin/lean',
    'checker': '/workspace/scratch/ab208c869d0b/runtime_recovery/runtime36/checker/.lake/build/bin/lean4checker',
    'export_receipt': '/workspace/scratch/ab208c869d0b/original_artifacts/actual20_r1_original_full/runtime-provenance/export_receipt.json',
    'runtime_manifest': '/workspace/scratch/ab208c869d0b/original_artifacts/actual20_r1_original_full/runtime-provenance/runtime_manifest.json',
}.items():
    p = Path(path)
    raw = read_file(p)
    data['runtime_actual_readbacks'][name] = {'path': path, **raw_pin(raw), 'executed': False}
    if name in {'export_receipt', 'runtime_manifest'}:
        data['runtime_actual_readbacks'][name]['content'] = raw.decode()

spec = importlib.util.spec_from_file_location('r3_review_data_binding', R3 / 'payload/frozen_input_binding.py')
binding = importlib.util.module_from_spec(spec)
spec.loader.exec_module(binding)
loaded_helpers = []
original_loader = binding.load_module
def observe_loader(name, path):
    module = original_loader(name, path)
    if hasattr(module, "NATIVE_PROCESSES"):
        loaded_helpers.append((name, module))
    return module
binding.load_module = observe_loader
manifest, manifest_raw = binding.validate_payload(R3 / 'payload', raw_pin(read_file(R3 / 'payload/payload_manifest.json'))['sha256'])
context = binding.read_context(R3 / 'packet')
rows, selected, validation = binding.validate_texts(R3 / 'packet', context)
receipt = binding.actual_copy_receipt(R3 / 'packet', context, selected)
control, generated = binding.prepare_model(R3 / 'packet', manifest, manifest_raw, context, rows, selected, validation)
control_raw = binding.dumps(control)
assert control_raw == read_file(R3 / 'packet/control.json') == read_file(R3 / 'PREPARED_CONTROL.json')
for name, raw in generated.items():
    assert raw == read_file(R3 / 'packet' / name), name
assert binding.dumps(receipt) == generated['evidence/OLD62_COPY_RECEIPT.json']
rejections = []
for case in ['unadmitted_prefix', 'root_approval_raw_mutation', 'prefix_order_reversal']:
    bad = copy.deepcopy(context)
    prefix = bad['ACCEPTED_LOCAL_PREFIX5.json']
    if case == 'unadmitted_prefix':
        prefix['status'] = 'PENDING_ROOT_ADMISSION'
    elif case == 'root_approval_raw_mutation':
        prefix['root_admission']['content'] += ' '
    else:
        prefix['completed_order'].reverse()
    try:
        binding.validate_local_prefix(bad)
    except ValueError as error:
        rejections.append({'name': case, 'rejected': True, 'exception': type(error).__name__, 'message': str(error)})
    else:
        raise AssertionError('Mutation accepted: ' + case)
native_counters = {name: mod.NATIVE_PROCESSES for name, mod in loaded_helpers}
assert native_counters and all(v == 0 for v in native_counters.values())
data['production_data_execution'] = {
    'python_version': sys.version.split()[0],
    'operations': ['validate_payload', 'read_context', 'validate_texts', 'actual_copy_receipt', 'prepare_model'],
    'control': raw_pin(control_raw), 'rows': len(rows), 'full_endpoints': sum(r['full_endpoint_count'] for r in rows),
    'selected_actual_files': len(selected), 'generated': {k: raw_pin(v) for k,v in generated.items()},
    'byte_exact_control': True, 'byte_exact_generated': True,
    'rejections': rejections, 'native_counters': native_counters,
    'native_driver_main_imported_or_executed': False, 'runtime_executables_run': False,
    'provider_original_requests': 0, 'all_process_and_network_calls_blocked': True,
}
data['original_observation']['current_attempt_directory_absent_after_data_checks'] = not (R3 / 'native-attempt-1').exists()
assert data['original_observation']['current_attempt_directory_absent_after_data_checks']
raw = dumps(data).encode()
(OUT / 'INPUTS.json').write_bytes(raw)
print(json.dumps({'input': raw_pin(raw), 'payload': len(data['current_payload']),
                  'packet': len(data['current_packet']), 'control': raw_pin(control_raw),
                  'selected': len(selected), 'new_rows': len(rows), 'rejections': rejections,
                  'native_counters': native_counters}))
