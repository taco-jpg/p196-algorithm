import base64
import gzip
import hashlib
import json
import pathlib
import shutil

B = pathlib.Path(__file__).resolve().parent
P = B / 'packet'
P.mkdir(exist_ok=False)
module = 'NormalSixteenNineReturn'


def fp(data):
    if isinstance(data, str):
        data = data.encode()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
            'mode': '100644'}


def save(name, value):
    path = P / name
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('x') as f:
        json.dump(value, f, indent=2)
        f.write('\n')


names = [module + '.lean', module + 'Audit.lean', 'BUILD_SOURCE.py', 'SEAL_COMPONENT.py',
         'NEW_LEMMAS.lean.txt', 'ACTUAL_BODY.lean.txt', 'PUBLIC_INTERFACES.json',
         'PARENT_CONCLUSION_RETENTION.json', 'EXACT_PRIVATE_COPIES.json',
         'EXACT_ATTEMPT2_REPAIR.json', 'NAMESPACE_OVERLAY.json', 'MIRROR_API_BINDING.json',
         'INPUT_OBJECT_BINDINGS.json', 'verify_three_stages.py', 'LEAN_VERIFICATION.json',
         'compile.log', 'compile.resource.json', 'official_replay.log',
         'official_replay.resource.json', 'imported_audit.log', 'imported_audit.resource.json']
for name in names:
    shutil.copyfile(B / name, P / name)
parent = pathlib.Path('/workspace/scratch/cap-normal-sixteen-next-ancestor-0002')
row_parent = pathlib.Path('/workspace/scratch/cap-normal-sixteen-nine-filter-0001')
mirror = json.loads((B / 'MIRROR_API_BINDING.json').read_text())
refs = {
    'NormalSixteenNextAncestor.lean': parent / 'NormalSixteenNextAncestor.lean',
    'NormalSixteenNextAncestorAudit.lean': parent / 'NormalSixteenNextAncestorAudit.lean',
    'PARENT_LEAN_VERIFICATION.json': parent / 'LEAN_VERIFICATION.json',
    'PARENT_COMPONENT_REPORT.json': parent / 'packet/COMPONENT_REPORT.json',
    'PARENT_LOCAL_SOURCE_READBACK.json': parent / 'readback/LOCAL_SOURCE_READBACK.json',
    'NormalSixteenNineFilter.lean': row_parent / 'NormalSixteenNineFilter.lean',
    'UniformNineEntry.lean': pathlib.Path('/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.lean'),
    'ZeroGapGrowingNineMirrorTailForcesHighCut.lean': pathlib.Path(mirror['source_path']),
    'MIRROR_ACCEPTED_INPUT_RECEIPT.json': pathlib.Path(mirror['saved_current_input_receipt_path'])}
for name, path in refs.items():
    (P / 'references').mkdir(exist_ok=True)
    shutil.copyfile(path, P / 'references' / name)
save('REFERENCE_BINDINGS.json', {
    'schema': 1,
    'parent': {'commit': None, 'readback_commit': None,
               'local_packet_tree': '3070bd73372bfddd8560167ad8210a04b9abdc28',
               'qualification': 'The complete checked parent has a sealed local packet and readback. Immutable Git publication is pending the shared quota recovery.'},
    'original49_source': {'commit': '15ea64a76d9641bc547817268a071e334e83b16a',
                          'root': 'research/checkpoints/f86-middle-eleven-twelve-ten-seventeen-one-nine-nine-uniform-entry-20261225'},
    'existing_row_parent': {'commit': 'e6ebad64d3d22e70ad78b28025ba536a7fdc4b71',
                            'readback': 'd75f9024e7fc96711dee455d8932e2267ee2d65d'},
    'rows': {name: fp(path.read_bytes()) for name, path in refs.items()}})
failed = pathlib.Path('/workspace/scratch/cap-normal-sixteen-nine-return-0001')
failed_names = [module + '.lean', module + 'Audit.lean', 'BUILD_SOURCE.py', 'NEW_LEMMAS.lean.txt',
                'ACTUAL_BODY.lean.txt', 'PUBLIC_INTERFACES.json', 'PARENT_CONCLUSION_RETENTION.json',
                'EXACT_PRIVATE_COPIES.json', 'MIRROR_API_BINDING.json', 'INPUT_OBJECT_BINDINGS.json',
                'verify_three_stages.py', 'LEAN_VERIFICATION.json', 'compile.log', 'compile.resource.json']
for name in failed_names:
    target = P / 'history/attempt1' / name
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(failed / name, target)
binary = (B / (module + '.olean')).read_bytes()
compressed = gzip.compress(binary, mtime=0)
parts = []
for i, offset in enumerate(range(0, len(compressed), 300000)):
    data = compressed[offset:offset + 300000]
    text = base64.b64encode(data).decode() + '\n'
    name = f'object_segments/part-{i:04d}.txt'
    (P / name).parent.mkdir(exist_ok=True)
    (P / name).write_text(text)
    parts.append({'index': i, 'offset': offset, 'path': name, 'encoded': fp(text), 'decoded': fp(data)})
save('OBJECT_ENCODING.json', {'schema': 1, 'format': 'ordered-base64-chunks-of-one-gzip-member',
                             'parts': parts, 'gzip': fp(compressed), 'object': fp(binary)})
v = json.loads((B / 'LEAN_VERIFICATION.json').read_text())
failure = json.loads((failed / 'LEAN_VERIFICATION.json').read_text())
assert v['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and v['object'] == fp(binary)
assert failure['status'] == 'FAILED' and len(failure['stages']) == 1 and not (failed / (module + '.olean')).exists()
save('COMPONENT_REPORT.json', {
    'schema': 1, 'status': v['status'], 'source': v['source'], 'audit': v['audit'], 'object': v['object'],
    'public_interfaces': json.loads((B / 'PUBLIC_INTERFACES.json').read_text()),
    'actual_arguments': 51, 'original49_plus_hOne_hNine': True,
    'whole_parent_source_and_literal_conclusions_retained': True, 'new_public_assumptions': [],
    'new_width_premises': 0, 'guard': 'Q U L 30 = 9 and U 31 = 9, inside the existing conclusion.',
    'same_ancestor': 'A31=6, P31=16, V>=34 and L>=36; lowQ32=1 remains explicit.',
    'correlated_rows': [[6, 14, 8, 18, 1, 0, 1], [6, 14, 9, 9, 1, 1, 0], [9, 9, 9, 9, 0, 1, 0]],
    'column_order': ['U32', 'T32', 'R32', 'Q32', 'backU33', 'backT33', 'backR33'],
    'ancestor_branches': ['U32=6 implies P32=9, Matched A V 32 3 and backP32=0.',
                          'U32=9 implies P32=11, Matched A V 32 5 and backP32=1.'],
    'mirror_application': 'The existing accepted growing-nine mirror theorem at s=33 removes the false backU33=0 alternative when P32=9. It is not reproved.',
    'current_stage_seconds': [s['seconds'] for s in v['stages']], 'dependency_count': 34, 'axioms': v['axioms'],
    'failed_Lean_attempts': [{'path': 'history/attempt1/LEAN_VERIFICATION.json',
                              'seconds': failure['stages'][0]['seconds'], 'returncode': 1, 'timed_out': False,
                              'error': 'The first P196 namespace directory had no mirror-tail object. Import resolution stopped before theorem elaboration.',
                              'objects': 0, 'replay': 0, 'audit': 0}],
    'selected_component_Lean_processes': 3, 'total_current_component_Lean_processes': 4,
    'full_original196_endpoint_compiled': False, 'accepted_pool_change': 0, 'native_workflow_calls': 0,
    'provider_calls': 0, 'old_finite_enumeration_reruns': 0, 'independent_review': None, 'P196': 'UNDECIDED'})
save('SOURCE_SCOPE.json', {
    'schema': 1, 'status': 'CHECKED_CONDITIONAL_COMPONENT_FULL_ORIGINAL196_CHAIN_NOT_COMPILED',
    'new_module': module, 'current_actual_arguments': 51, 'new_public_assumptions': [],
    'new_scalar_proofs': 6, 'new_actual_history_join': 1, 'exact_private_row_copies': 5,
    'generic_mirror_tail_reproofs': 0, 'scope': 'Only the existing normal Q16/U29nine lane, selected Q30nine/U31nine history. Three exact current rows and SAME base3/base5 matched returns.',
    'full_parent_conclusion_retained': True, 'new_width_premises': 0, 'no_uniform_corridor_assumption': True,
    'no_lowQ_zero_Frame_at30_or32_assumed': True, 'no_realizability_or_branch_exhaustion_claim': True,
    'original_provider_calls': 0, 'old_Lean_reruns': 0, 'old_finite_enumeration_reruns': 0,
    'historical_full5145_runtime_equivalence_established': False, 'full_original196_endpoint_acceptance': False,
    'native_gate_approval': False,
    'builder_qualification': 'BUILD_SOURCE.py is the retained original builder and emits the failed first import-path order. Current source/audit are byte-exact to that first build. EXACT_ATTEMPT2_REPAIR.json and the current driver bind the sole namespace-path correction.',
    'prelaunch_snapshot_qualification': 'The repair record current_native_processes_before_launch=0 is historical; the selected current evidence has three actual PASS stages.',
    'Git_publication': 'Pending shared GitHub quota recovery; complete local packet and readback are sealed first.',
    'P196': 'UNDECIDED'})
print(json.dumps({'files_before_DATA': sum(p.is_file() for p in P.rglob('*')), 'carrier_parts': len(parts),
                  'object': v['object'], 'selected_seconds': [s['seconds'] for s in v['stages']]}))
