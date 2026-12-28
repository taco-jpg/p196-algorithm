import base64
import gzip
import hashlib
import json
import pathlib
import re
import shutil

B = pathlib.Path(__file__).resolve().parent
P = B / 'packet'
P.mkdir(exist_ok=False)
module = 'NormalSixteenNextAncestor'


def fp(data):
    if isinstance(data, str):
        data = data.encode()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(), 'mode': '100644'}


def save(name, value):
    path = P / name
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('x') as f:
        json.dump(value, f, indent=2, ensure_ascii=False)
        f.write('\n')


names = [module + '.lean', module + 'Audit.lean', 'BUILD_SOURCE.py', 'SEAL_COMPONENT.py',
         'NEW_LEMMAS.lean.txt', 'ACTUAL_BODY.lean.txt', 'PUBLIC_INTERFACES.json',
         'PARENT_CONCLUSION_RETENTION.json', 'EXACT_PRIVATE_COPIES.json',
         'EXACT_ATTEMPT2_REPAIR.json', 'INPUT_OBJECT_BINDINGS.json', 'verify_three_stages.py',
         'LEAN_VERIFICATION.json', 'compile.log', 'compile.resource.json', 'official_replay.log',
         'official_replay.resource.json', 'imported_audit.log', 'imported_audit.resource.json']
for name in names:
    shutil.copyfile(B / name, P / name)
parent = pathlib.Path('/workspace/scratch/cap-normal-sixteen-nine-filter-0001')
matched = pathlib.Path('/workspace/scratch/uniform-nine-matched-ancestor-ports-0001')
room = pathlib.Path('/workspace/scratch/root64-uniform-one-boundary')
refs = {
    'NormalSixteenNineFilter.lean': parent / 'NormalSixteenNineFilter.lean',
    'NormalSixteenNineFilterAudit.lean': parent / 'NormalSixteenNineFilterAudit.lean',
    'PARENT_LEAN_VERIFICATION.json': parent / 'LEAN_VERIFICATION.json',
    'UniformNineEntry.lean': pathlib.Path('/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.lean'),
    'NineMatchedAncestorPorts.lean': matched / 'NineMatchedAncestorPorts.lean',
    'MATCHED_TRANSFER_LEAN_VERIFICATION.json': matched / 'LEAN_VERIFICATION.json',
    'UniformOneBoundary.lean': room / 'UniformOneBoundary.lean',
    'MATCHED_ROOM_LEAN_VERIFICATION.json': room / 'LEAN_VERIFICATION.json'}
for name, path in refs.items():
    (P / 'references').mkdir(exist_ok=True)
    shutil.copyfile(path, P / 'references' / name)
api_rows = []
for file, theorem, object_path in [
    ('NineMatchedAncestorPorts.lean', 'same_matched_ancestor_transfer', matched / 'NineMatchedAncestorPorts.olean'),
    ('UniformOneBoundary.lean', 'matched_terminal_room', room / 'UniformOneBoundary.olean')]:
    text = (P / 'references' / file).read_text()
    start = text.index('theorem ' + theorem)
    api_rows.append({'file': file, 'theorem': theorem, 'complete_header': text[start:text.index(':=', start)].rstrip(),
                     'source': fp(text), 'object_path': str(object_path), 'object': fp(object_path.read_bytes()),
                     'usage': 'Existing public theorem application; no duplicate proof development.'})
save('REFERENCE_BINDINGS.json', {
    'schema': 1, 'parent': {'commit': 'e6ebad64d3d22e70ad78b28025ba536a7fdc4b71',
                           'root': 'research/checkpoints/f86-general-normal-sixteen-nine-filter',
                           'readback': 'd75f9024e7fc96711dee455d8932e2267ee2d65d'},
    'original49_source': {'commit': '15ea64a76d9641bc547817268a071e334e83b16a',
                          'root': 'research/checkpoints/f86-middle-eleven-twelve-ten-seventeen-one-nine-nine-uniform-entry-20261225'},
    'rows': {name: fp(path.read_bytes()) for name, path in refs.items()},
    'reused_public_APIs': api_rows})
failed = pathlib.Path('/workspace/scratch/cap-normal-sixteen-next-ancestor-0001')
failed_names = [module + '.lean', module + 'Audit.lean', 'BUILD_SOURCE.py', 'NEW_LEMMAS.lean.txt',
                'ACTUAL_BODY.lean.txt', 'PUBLIC_INTERFACES.json', 'PARENT_CONCLUSION_RETENTION.json',
                'EXACT_PRIVATE_COPIES.json', 'INPUT_OBJECT_BINDINGS.json', 'verify_three_stages.py',
                'LEAN_VERIFICATION.json', 'compile.log', 'compile.resource.json']
for name in failed_names:
    target = P / 'history' / 'attempt1' / name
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
    'new_width_premises': 0, 'derived_ancestor_bounds': 'Under Q30=9: 1<=A31<=6, A31<=P32<=A31+10, A31<=U32<=A31+9.',
    'derived_ancestor_alternative': 'Matched A V 32 (P32-A31), or the exact upper wrap A32=9, P32=A31+10, U32=2*A31+2, backA32=backA33=1, lowA33=0.',
    'derived_guarded_normal_return': '(backU32=1 or U31=9) rules out that upper wrap, forcing the SAME matched ancestor at32 and V>=34/L>=36.',
    'selected_history': 'Only the existing normal Q16 exit with U28=1, U29=9, Q30=9. No future-nine lowQ0 frame is assumed.',
    'current_stage_seconds': [x['seconds'] for x in v['stages']], 'dependency_count': 32, 'axioms': v['axioms'],
    'failed_Lean_attempts': [{'path': 'history/attempt1/LEAN_VERIFICATION.json',
                              'seconds': failure['stages'][0]['seconds'], 'returncode': 1, 'timed_out': False,
                              'error': 'The inferred normal transfer equation retained 31+1/31+2 indices. Explicit typing and a narrow subtraction scalar repair the actual mismatch.',
                              'objects': 0, 'replay': 0, 'audit': 0}],
    'selected_component_Lean_processes': 3, 'total_current_component_Lean_processes': 4,
    'full_original196_endpoint_compiled': False, 'accepted_pool_change': 0, 'native_workflow_calls': 0,
    'provider_calls': 0, 'old_finite_enumeration_reruns': 0, 'independent_review': None, 'P196': 'UNDECIDED'})
save('SOURCE_SCOPE.json', {
    'schema': 1, 'status': 'CHECKED_CONDITIONAL_COMPONENT_FULL_ORIGINAL196_CHAIN_NOT_COMPILED',
    'new_module': module, 'current_actual_arguments': 51, 'new_public_assumptions': [],
    'new_scalar_proofs': 7, 'new_actual_history_join': 1, 'exact_private_row_copies': 4,
    'generic_matched_transfer_reproofs': 0, 'generic_matched_room_reproofs': 0,
    'scope': 'A/P/U column32 bounds and matched-versus-upper-wrap alternative on the already checked Q30=9 rows. Upper wrap is eliminated only under the derived reflected-carry/U31=9 guard.',
    'full_parent_conclusion_retained': True, 'new_width_premises': 0, 'no_uniform_corridor_assumption': True,
    'no_lowQ_zero_Frame_at30_assumed': True, 'no_realizability_or_branch_exhaustion_claim': True,
    'original_provider_calls': 0, 'old_Lean_reruns': 0, 'old_finite_enumeration_reruns': 0,
    'historical_full5145_runtime_equivalence_established': False, 'full_original196_endpoint_acceptance': False,
    'native_gate_approval': False,
    'attempt2_prelaunch_snapshot': 'EXACT_ATTEMPT2_REPAIR.new_native_stages_started=0 was recorded before launch; current selected stage counters are the saved three PASS records, and one prior failed compile remains preserved.',
    'Git_publication': 'Pending shared GitHub quota recovery; complete local packet and readback will be sealed first.',
    'P196': 'UNDECIDED'})
print(json.dumps({'files_before_DATA': sum(p.is_file() for p in P.rglob('*')), 'carrier_parts': len(parts),
                  'object': v['object'], 'selected_seconds': [s['seconds'] for s in v['stages']]}))
