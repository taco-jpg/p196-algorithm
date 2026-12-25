"""Independent six-file source review; no imported application code executes."""
from pathlib import Path
import ast
import copy
import hashlib
import json

R = Path('/workspace/scratch/41adaf5a294f')
D = R / 'first36_reachable_constructor'
P = D / 'packet/source/dfa196_search'
OLD = D / 'original37/dfa196_search'
DERIVATION = '470678b4c2c3cb645e27e9bc164c1d35100cfa15b97bf836e68b1b0799fa05a2'
PINS = {
    'direct36_binding.json': '1fd6bc81707e82eb202a040df93dbfc97af092d240486f32d39a01c17e1ee904',
    'direct36_records.py': '9c7f0be5e3ab6323f7a6e1c5331c50f4bbdfc6ca996bd2e88b062122afce3e3f',
    'prefix_exclusion_direct36.py': '39621b5523dd29bc66169fcb3074bfd4797cb87d4722efa552ef76a0af6fd1db',
    'reachable_cutoff_adapter.py': '0e2f956ae6d87209153718dd79996bb477f2d2a771ed89a0c19199b8fee405b4',
    'reachable_cutoff_gate.py': 'dcd7e774ac14731f1b8346685cce5d78a0268959652bb89d104ff2fb82e3a325',
    'run_actual196_direct36.py': 'd5e81bbe056139ad9c8ceee365eff4ba6a934be83463fb817a870476685a4050',
}
ORIGINAL_PINS = {
    'direct37_binding.json': 'e4cdd1252d79957da80c3df2c1ae56191c3f61a50d8ca20d50ce6c7404ccb09e',
    'direct37_records.py': 'c85ff5b79aa418f9e2b441bcfab38de2f743d6a2b541492fad97bf835b257dcb',
    'prefix_exclusion_direct37.py': 'aaf387036f7dfb6ea7fd1d087702e32df5f22d4dc52055e616e262958e46c9e0',
    'run_actual196_direct37.py': '1e2083cc46390d01dde6e0b18f37b2b6c6ac893b259e4551a4de29aef679c2c8',
}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def canonical(data):
    return json.dumps(data, sort_keys=True, separators=(',', ':'), allow_nan=False)


def main():
    need(__debug__, 'Unoptimized source review required')
    out = D / 'independent_derivative_review.json'
    need(not out.exists(), 'Prior independent source review must be preserved')
    path = D / 'packet/source_derivation.json'
    need(sha(path) == DERIVATION, 'Frozen six-file derivative changed')
    derivation = read(path)
    need(derivation['states'] == 36 and derivation['predecessor_states'] == 37 and
         derivation['generator_sha256'] == sha(D / 'derive_direct36.py') ==
         '3e163ebd52ade2d464c5cd56154a4e2b174ce7aeda20c3c1b007a746235df83a',
         'Owned derivative/source generator differs')
    need({row['path']: row['sha256'] for row in derivation['files']} ==
         {'dfa196_search/' + name: digest for name, digest in PINS.items()},
         'Exact new six-file inventory required')
    for name, digest in PINS.items():
        need(sha(P / name) == digest, 'Actual new source differs: ' + name)
        if name.endswith('.py'):
            ast.parse((P / name).read_bytes(), filename=name)
    for name, digest in ORIGINAL_PINS.items():
        need(sha(OLD / name) == digest, 'Completed37 source changed: ' + name)
    names = {'prefix': 'prefix_exclusion_direct36.py',
             'records': 'direct36_records.py', 'driver': 'run_actual196_direct36.py'}
    inverse_counts = {}
    for kind, name in names.items():
        recovered = (P / name).read_text()
        edits = derivation['deltas'][kind]
        for edit in reversed(edits):
            need(recovered.count(edit['after']) == edit['occurrences'],
                 'Ambiguous inverse for ' + kind + '/' + edit['label'])
            recovered = recovered.replace(edit['after'], edit['before'])
        need(recovered == (OLD / name.replace('direct36', 'direct37')).read_text(),
             'Source differs outside the declared ' + kind + ' delta')
        inverse_counts[kind] = len(edits)
    original = read(OLD / 'direct37_binding.json')
    binding = read(P / 'direct36_binding.json')
    inverse = copy.deepcopy(binding)
    del inverse['reachable_cutoff_order']
    del inverse['reachable_cutoff_gate']
    inverse['states'] = 37
    inverse['predecessor_construction'] = original['predecessor_construction']
    need((json.dumps(inverse, indent=2) + '\n').encode() ==
         (OLD / 'direct37_binding.json').read_bytes(), 'Binding inverse is not byte exact')
    need(binding['states'] == 36 and binding['completed_refinements'] == 6805 and
         binding['reachable_cutoff_order'] == 'anchor20-symbol19-reachable-prefix-first-occurrence',
         'New state/cursor/ordering declaration differs')
    for key in ['incoming_profile_gate', 'anchored_successor_gate', 'anchored_successor_order']:
        need(canonical(binding[key]) == canonical(original[key]), 'Prior proof binding changed')
    predecessor_path = D / 'original37/original_terminal_readback.json'
    need(sha(predecessor_path) == derivation['predecessor_readback_sha256'] ==
         'edbe0442996443146c20429421edf769b6c2d4a0d3a25fe9d45f3303aadaf7e1',
         'Original37 complete intake differs')
    prior = read(predecessor_path)
    predecessor = binding['predecessor_construction']
    need(prior['status'] == 'PASS_ORIGINAL_ARTIFACT_AND_COMPLETE_QUERY_RECORDS' and
         prior['outcome'] == predecessor['outcome'] == 'UNKNOWN' and
         prior['run_id'] == predecessor['run'] == 51686311290 and
         prior['source_commit'] == predecessor['source_commit'] ==
         '8d91d3b8cb0c5ff5a715035e8bdcfba575d3b26a' and
         prior['artifact_id'] == predecessor['artifact'] and
         prior['artifact_sha256'] == predecessor['artifact_sha256'] and
         prior['query']['query_sha256'] == predecessor['original_query_sha256'] and
         predecessor['repeated'] is False and predecessor['native_search_state_reused'] is False and
         predecessor['new_refinements'] == 0 and
         predecessor['preceding_constructor'] == original['predecessor_construction'],
         'Actual37 predecessor history is incomplete or reused')
    gate = R / 'anchored_reachable_constructor/native_binding'
    pin_path = gate / 'reachable_cutoff_pin.json'
    need(sha(pin_path) == derivation['reachable_gate_pin_sha256'] ==
         'd6af506471cc7aade13e7329c38b4c88cf4b5111b55df6fa4f5f22aaa9455319' and
         canonical(read(pin_path)) == canonical(binding['reachable_cutoff_gate']),
         'Actual composed4/10 pin differs')
    guard_review = gate / 'independent_source_review.json'
    need(sha(guard_review) == '0b058c1038cf3d4e9fcca145c628d6c8f74f4fbd72348c39d3dbefafb0e16269',
         'Independent guard review differs')
    readback_path = gate / 'readback/attempt_0001/readback.json'
    need(sha(readback_path) == '979f52035272c34d4d5df83f1c1e6a80a7387132b30040f5ad3c632c00e7de1d',
         'Actual first metadata readback differs')
    actual = read(readback_path)
    need(actual['status'] == 'PASS_ACTUAL_REACHABLE_CUTOFF_COPY_READBACK' and
         actual['module_count'] == 4 and actual['endpoint_count'] == 10 and
         actual['source_file_count'] == 57 and actual['copied_file_count'] == 59 and
         actual['original_inputs_unchanged'] is True and
         actual['pin_sha256'] == sha(pin_path) and
         actual['guard_sha256'] == PINS['reachable_cutoff_gate.py'] and
         actual['identity']['proof_group_counts'] == {'reachable': [3, 7], 'bridge': [1, 3]} and
         actual['identity']['normalization']['same_representative_satisfies_old380_prefix_seen'] is True,
         'Actual distinct proof-group evidence incomplete')
    for key in ['checker_calls', 'compile_calls', 'old_controls', 'proof_replays', 'solver_calls']:
        need(actual[key] == 0, 'Evidence readback repeated an accepted operation')
    controls = D / 'controls/result.json'
    need(sha(controls) == '3070ba821e8ebe86724d3ac2ee9748eb40e4ec6a44be5f4bb41109059e5890d9',
         'Actual new-emitter controls changed')
    tests = read(controls)
    need(tests['status'] == 'PASS' and tests['adapter_sha256'] == PINS['reachable_cutoff_adapter.py'] and
         tests['control_program_sha256'] == sha(D / 'controls/test_reachable_cutoff.py') and
         tests['independent_review_sha256'] == sha(D / 'controls/independent_controls_review.json') and
         sum(len(row['valuations']) for row in tests['sizes']) == 16 and
         len(tests['preflight_rejections']) == 4 and
         tests['old_control_calls'] == tests['old_emitter_calls'] ==
         tests['native_query_calls'] == tests['solver_calls'] == tests['Lean_calls'] == 0,
         'New controls do not match the actual source')
    def node(source, name):
        return next(n for n in ast.parse(source).body
                    if isinstance(n, ast.FunctionDef) and n.name == name)
    need(ast.dump(node((P / 'direct36_records.py').read_text(), 'checked_terminal'), include_attributes=False) ==
         ast.dump(node((OLD / 'direct37_records.py').read_text(), 'checked_terminal'), include_attributes=False),
         'Original terminal/candidate checking function changed')
    driver = (P / 'run_actual196_direct36.py').read_text()
    need(driver.count('reachable_cutoff_adapter.add_reachable_cutoff_order(learner, anchored_extension)') == 1 and
         driver.index('anchored_successor_adapter.add_anchored_successor_order') <
         driver.index('reachable_cutoff_adapter.add_reachable_cutoff_order'),
         'New block does not follow the retained original anchor block exactly once')
    need(1 + 310*36**3 + 605*36**2 == derivation['closure_clauses'] == 15247441 and
         75*36**2 + 12*36 + 1 == derivation['global_safety_clauses'] == 97633 and
         derivation['anchored_clauses'] == 23956 and derivation['anchored_new_variables'] == 6096 and
         derivation['reachable_clauses'] == 12951 and derivation['reachable_new_variables'] == 16 and
         derivation['reachable_literals'] == 2460166 and derivation['reachable_maximum_clause_length'] == 685,
         'Original36 or new-block bookkeeping differs')
    report = {
        'schema': 'p196-direct36-six-file-independent-review-v1',
        'status': 'PASS_DIRECT36_SIX_FILE_DERIVATIVE_REVIEW',
        'states': 36, 'parent_states': 37, 'source_derivation_sha256': DERIVATION,
        'source_sha256': {'dfa196_search/' + k: v for k, v in PINS.items()},
        'original_source_sha256': ORIGINAL_PINS, 'inverse_recovery': 'EXACT',
        'inverse_edit_counts': inverse_counts, 'binding_inverse_recovery': 'EXACT_ORIGINAL_BYTES',
        'source_review_program_sha256': sha(Path(__file__).resolve()),
        'new_proof_pin_sha256': sha(pin_path), 'actual_proof_readback_sha256': sha(readback_path),
        'independent_guard_review_sha256': sha(guard_review),
        'actual_new_controls_sha256': sha(controls),
        'checked_terminal_ast_unchanged': True,
        'original_9_62_and_4_16_bindings_unchanged': True,
        'new_4_10_groups_separately_identified': True,
        'original37_unknown_intake_and_nested_history_retained': True,
        'unknown_reachable_cutoff_and_unused_tail_permitted': True,
        'findings': [
            'The new block follows the unchanged old anchor block exactly once; cutoff bits introduce no replacement transition or final constraints.',
            'Same-representative Bridge1/3 closes the existential-composition obligation for reachable3/7 plus fixed380 prefixSeen.',
            'All unrelated driver, records, prefix, closure, safety, seed, sample, finish, proof-capture and candidate-check bytes reconstruct the completed37 source exactly.',
            'Actual4/10 acceptance, first metadata copy/readback and the16 synthetic valuations are bound by their existing receipts; none executed during this review.'
        ],
        'blocking_findings': [], 'full_operations_review': 'PENDING_FROZEN_COMPLETE_PACKET',
        'compiler_calls': 0, 'kernel_replays': 0, 'guard_calls': 0, 'adapter_calls': 0,
        'control_calls': 0, 'solver_calls': 0, 'native_queries': 0, 'reference_mutations': 0,
        'p196_status': 'UNRESOLVED'}
    with out.open('x') as handle:
        json.dump(report, handle, indent=2)
        handle.write('\n')
    print(json.dumps({'status': report['status'], 'sha256': sha(out), 'source_files': 6,
                      'native_queries': 0, 'guard_calls': 0}))


if __name__ == '__main__':
    main()
