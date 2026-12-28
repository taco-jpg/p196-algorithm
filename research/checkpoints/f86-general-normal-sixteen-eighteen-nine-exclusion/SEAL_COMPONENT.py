import base64
import gzip
import hashlib
import json
import pathlib
import shutil

B = pathlib.Path(__file__).resolve().parent
P = B / 'packet'
P.mkdir(exist_ok=False)
module = 'NormalSixteenEighteenNineExclusion'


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
         'EXACT_ATTEMPT2_REPAIR.json', 'ENVIRONMENT_BINDING.json', 'FUTURE_API_BINDING.json',
         'SUPPLIER_PUBLICATION_BINDINGS.json', 'INPUT_OBJECT_BINDINGS.json',
         'verify_three_stages.py', 'LEAN_VERIFICATION.json', 'compile.log',
         'compile.resource.json', 'official_replay.log', 'official_replay.resource.json',
         'imported_audit.log', 'imported_audit.resource.json']
for name in names:
    shutil.copyfile(B / name, P / name)
parent = pathlib.Path('/workspace/scratch/cap-normal-sixteen-nine-return-0002')
future = pathlib.Path('/workspace/scratch/audit-complementary-future-nine-eighteen-nine-0001')
future_bundle = pathlib.Path('/workspace/scratch/audit-u26-one-complementary-convergence34-components-0001')
refs = {
    'NormalSixteenNineReturn.lean': parent / 'NormalSixteenNineReturn.lean',
    'NormalSixteenNineReturnAudit.lean': parent / 'NormalSixteenNineReturnAudit.lean',
    'PARENT_LEAN_VERIFICATION.json': parent / 'LEAN_VERIFICATION.json',
    'PARENT_COMPONENT_REPORT.json': parent / 'packet/COMPONENT_REPORT.json',
    'PARENT_SOURCE_READBACK.json': parent / 'publication_readback/SOURCE_READBACK.json',
    'PARENT_PUBLICATION_COMPLETE.json': parent / 'PUBLICATION_COMPLETE.json',
    'NAMESPACE_OVERLAY.json': parent / 'NAMESPACE_OVERLAY.json',
    'UniformNineEntry.lean': pathlib.Path('/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.lean'),
    'ComplementaryFutureNineEighteenNine.lean': future / 'ComplementaryFutureNineEighteenNine.lean',
    'ComplementaryFutureNineEighteenNineAudit.lean': future / 'ComplementaryFutureNineEighteenNineAudit.lean',
    'FUTURE_LEAN_VERIFICATION.json': future / 'LEAN_VERIFICATION.json',
    'FUTURE_SOURCE_READBACK.json': future_bundle / 'readback/SOURCE_READBACK.json'}
for name in ['compile.log', 'official_replay.log', 'imported_audit.log',
             'compile.resource.json', 'official_replay.resource.json', 'imported_audit.resource.json']:
    if (future / name).exists():
        refs['future/' + name] = future / name
for name, path in refs.items():
    target = P / 'references' / name
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(path, target)
supplier = json.loads((B / 'SUPPLIER_PUBLICATION_BINDINGS.json').read_text())
assert fp((P / 'references/FUTURE_SOURCE_READBACK.json').read_bytes()) == {
    k: supplier['readback'][k] for k in ['bytes', 'sha256', 'git_blob_sha1', 'mode']}
save('REFERENCE_BINDINGS.json', {
    'schema': 1,
    'parent': {'commit': '795fb5306286ec20566128ddfab7f41b0fcf8f1f',
               'whole_tree': '200ab4e48299a9df1289208e4216a281a926618e',
               'packet_tree': 'aa0c99f1e2b62e7c19f147ae9ec516a1f77abbad',
               'root': 'research/checkpoints/f86-general-normal-sixteen-nine-return',
               'readback_commit': '6da666b16a6a45c5d27a05604b915e1b1c854871',
               'readback_root': 'research/checkpoints/f86-general-normal-sixteen-nine-return-readback'},
    'future_supplier': supplier['candidate'], 'future_readback': supplier['readback'],
    'original49_source': {'commit': '15ea64a76d9641bc547817268a071e334e83b16a',
                          'root': 'research/checkpoints/f86-middle-eleven-twelve-ten-seventeen-one-nine-nine-uniform-entry-20261225'},
    'rows': {name: fp(path.read_bytes()) for name, path in refs.items()}})
failed = pathlib.Path('/workspace/scratch/cap-normal-sixteen-eighteen-nine-exclusion-0001')
for path in sorted(failed.iterdir()):
    if path.is_file() and path.suffix != '.olean':
        target = P / 'history/attempt1' / path.name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, target)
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
run = json.loads((B / 'LEAN_VERIFICATION.json').read_text())
failure = json.loads((failed / 'LEAN_VERIFICATION.json').read_text())
assert run['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and run['object'] == fp(binary)
assert failure['status'] == 'FAILED' and len(failure['stages']) == 1 and not (failed / (module + '.olean')).exists()
save('COMPONENT_REPORT.json', {
    'schema': 1, 'status': run['status'], 'source': run['source'], 'audit': run['audit'], 'object': run['object'],
    'public_interfaces': json.loads((B / 'PUBLIC_INTERFACES.json').read_text()),
    'generic_arguments': 25, 'actual_arguments': 51, 'original49_plus_hOne_hNine': True,
    'whole_parent_source_and_literal_conclusions_retained': True, 'new_public_assumptions': [],
    'new_actual_width_premises': 0,
    'actual_consequence': 'Q U L 30 = 9 -> U 31 = 9 -> Q U L 32 = 18 -> Q U L 33 != 9',
    'generic_consequence': 'Under the exact 25-argument SAME-Q future and T/R carry interface, T(i+1)=14, R(i+1)=8, Q(i+1)=18 excludes Q(i+2)=9.',
    'generic_future_supplier_reproofs': 0,
    'contradiction_cases': [
        'Assuming Q-next=9, the existing 9/18/9 future supplier forces the following Q=18.',
        'The R-next=9 branch has lowR-following=0 and reflected R-following=1, excluding Q-following=18.',
        'The T-next=6/R-next=14 branch has lowT-following=0 and lowR-following=1. Its opposite middle cuts force R-following<=17, again excluding Q-following=18.'],
    'actual_future_index': 31, 'actual_room_source': 'Inherited 36<=L; no new top-level room assumption.',
    'current_stage_seconds': [s['seconds'] for s in run['stages']],
    'dependency_count': 36, 'axioms': run['axioms'],
    'failed_Lean_attempts': [{'path': 'history/attempt1/LEAN_VERIFICATION.json',
                             'seconds': failure['stages'][0]['seconds'], 'returncode': 1, 'timed_out': False,
                             'error': 'Two private hypothesis names were unused under warningAsError. The selected correction only prefixes these names and their clear references with underscores.',
                             'objects': 0, 'replay': 0, 'audit': 0}],
    'selected_component_Lean_processes': 3, 'total_current_component_Lean_processes': 4,
    'full_original196_endpoint_compiled': False, 'accepted_pool_change': 0,
    'native_workflow_calls': 0, 'provider_calls': 0, 'finite_enumerations': 0,
    'old_Lean_or_DATA_suite_reruns': 0, 'independent_review': None, 'P196': 'UNDECIDED'})
save('SOURCE_SCOPE.json', {
    'schema': 1, 'status': 'CHECKED_CONDITIONAL_COMPONENT_FULL_ORIGINAL196_CHAIN_NOT_COMPILED',
    'new_module': module, 'generic_arguments': 25, 'current_actual_arguments': 51,
    'new_public_assumptions': [], 'new_actual_width_premises': 0,
    'new_private_proofs': 5, 'exact_private_copies': 5, 'new_generic_actual_row_proofs': 1,
    'new_fixed_history_public_join': 1, 'whole_parent_conclusion_retained': True,
    'scope': 'Only the owned normal Q16 / U29nine lane; selected Q30nine, U31nine, Q32eighteen history.',
    'no_uniform_corridor_assumption': True, 'no_lowQ_zero_Frame_at30_or32_assumed': True,
    'no_realizability_or_branch_exhaustion_claim': True,
    'generic_future_supplier_reproofs': 0, 'fixed_history_Audit_consumer_imports': 0,
    'original_provider_calls': 0, 'old_Lean_reruns': 0, 'finite_enumerations': 0,
    'historical_full5145_runtime_equivalence_established': False,
    'full_original196_endpoint_acceptance': False, 'native_gate_approval': False,
    'builder_qualification': 'The retained builder uses the separately retained NEW_LEMMAS text. The exact selected source follows the three private-name substitutions in EXACT_ATTEMPT2_REPAIR; no public statement, actual proof body or audit changed.',
    'prelaunch_snapshot_qualification': 'current_native_processes_before_launch=0 is the retained issuance snapshot; the selected saved result contains three actual PASS stages.',
    'P196': 'UNDECIDED'})
print(json.dumps({'files_before_DATA': sum(p.is_file() for p in P.rglob('*')), 'carrier_parts': len(parts),
                  'object': run['object'], 'selected_seconds': [s['seconds'] for s in run['stages']]}))
