#!/usr/bin/env python3
"""Data-only review of the frozen recovery-v2 contract; never imports gate code."""
from pathlib import Path
import ast
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/472fcb6ef11b/rup_batch/resumed836')
CONTROL = ROOT / 'hosted_preparation_recovery_v2/controls'
OUT = CONTROL.parent / 'independent_review'
ORIGINAL = ROOT / 'original'
PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pin(path):
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data), 'sha256': sha(data)}


def read_json(path):
    return json.loads(path.read_text())


def source_prints(source):
    namespaces, names = [], []
    for line in source.splitlines():
        line = line.strip()
        if line.startswith('namespace '):
            namespaces.append(line.split()[1])
        elif line == 'end' or line.startswith('end '):
            assert namespaces, 'Unexpected namespace end'
            namespaces.pop()
        elif line.startswith('#print axioms '):
            name = line[len('#print axioms '):]
            names.append(name if name.startswith('Agent104.') else '.'.join(namespaces + [name]))
    assert not namespaces
    return names


manifest_path = CONTROL / 'controls_manifest.json'
assert pin(manifest_path)['sha256'] == '194a04e062dffb288b8dfb7ee85697998e5f872296cc319197acc92151f7c34d'
manifest = read_json(manifest_path)
file_identities = {}
for name, expected in manifest['files'].items():
    data = (CONTROL / name).read_bytes()
    actual = {'bytes': len(data), 'sha256': sha(data),
              'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}
    assert actual == expected, name
    if name.endswith('.py'):
        ast.parse(data, filename=name)
    file_identities[name] = actual
assert len(file_identities) == 19

plan = read_json(CONTROL / 'plan.json')
restoration = read_json(CONTROL / 'restoration_plan.json')
protected = read_json(CONTROL / 'accepted_imports107.json')
names = read_json(CONTROL / 'endpoint_names.json')
declarations = read_json(CONTROL / 'original_declarations.json')
assert len(declarations) == 836

baseline = {row['module']: {'source_sha256': row['source']['sha256'],
                           'object_sha256': row['object']['sha256']}
            for row in restoration['baseline']['source_object_pairs']}
additions = {row['module']: {'source_sha256': row['source']['sha256'],
                            'object_sha256': row['object']['sha256']}
             for row in restoration['additional_accepted_pairs']}
assert len(baseline) == 99 and len(additions) == 8
assert not set(baseline) & set(additions)
assert baseline == plan['input']['accepted_imports']
assert protected == baseline | additions and len(protected) == 107
assert restoration['baseline']['original_map_sha256'] == '5d8a69084855299556edf0ccddabdd379fcc2a8bef7a04d4bf931ff32a7a57f3'
assert len(restoration['selected_source_object_members']) == 16
assert len(restoration['selected_original_evidence_members']) == 49

generation_path = ORIGINAL / 'next_interval_20104_20167/global_binding/generation.json'
assert pin(generation_path)['sha256'] == '35072cd4bb58ce27582b603f29e9f8b08b18e6d0b669af3a18c71840ef32233a'
generation = read_json(generation_path)
bindings_closure = set(generation['inherited_accepted_imports'])
assert len(bindings_closure) == 31
for module, record in generation['inherited_accepted_imports'].items():
    assert protected[module] == {k: record[k] for k in ('source_sha256', 'object_sha256')}

local_graph = {row['module']: row['imports'] for row in restoration['additional_accepted_pairs']}
local_graph[PREFIX + 'RupComposition'] = []
local_seen = set()


def visit_local(module):
    if not module.startswith('P196.') or module in local_seen:
        return
    assert module in local_graph
    local_seen.add(module)
    for dependency in local_graph[module]:
        visit_local(dependency)


for module in [PREFIX + 'SavedRup20040_20103Local37', PREFIX + 'SignedRenaming']:
    visit_local(module)
assert len(local_seen) == 9
expected_closures = [local_seen, bindings_closure, local_seen | bindings_closure]
assert len(expected_closures[-1]) == 39

targets = plan['targets']
assert [target['module'] for target in targets] == manifest['target_modules']
assert not set(manifest['target_modules']) & set(protected)
target_results = []
sources = {}
all_names = []
for index, target in enumerate(targets):
    module = target['module']
    source_path = CONTROL / target['source_path']
    source_bytes = source_path.read_bytes()
    source = source_bytes.decode()
    sources[module] = source
    assert sha(source_bytes) == target['source_sha256']
    assert len(source_bytes) == target['source_bytes']
    selected = [d for d in declarations if d['module'] == module]
    assert [d['name'] for d in selected] == names[module]
    assert source_prints(source) == names[module]
    assert len(names[module]) == target['endpoint_count'] == [256, 515, 65][index]
    assert len(set(names[module])) == len(names[module])
    all_names.extend(names[module])
    for declaration in selected:
        original_path = ORIGINAL / declaration['source_relative_to_original']
        assert original_path.read_bytes() == source_bytes
        start = sum(len(line) for line in source.splitlines(keepends=True)[:declaration['source_line'] - 1])
        finish = source.index(':=', start)
        header = source[start:finish]
        assert header == declaration['declaration_header_before_assignment']
        assert sha(header.encode()) == declaration['header_sha256']
        assert declaration['source_sha256'] == target['source_sha256']
    audit = (CONTROL / target['audit_path']).read_text()
    expected_audit = 'import ' + module + '\n' + ''.join(
        '#check ' + name + '\n#print axioms ' + name + '\n' for name in names[module])
    assert audit == expected_audit
    assert set(target['accepted_imports']) == expected_closures[index]
    assert target['accepted_import_count'] == [9, 31, 39][index]
    expected_new = [] if index < 2 else [targets[0]['module'], targets[1]['module']]
    assert target['new_prerequisites'] == expected_new
    assert target['complete_closure_count'] == len(expected_closures[index]) + len(expected_new)
    target_results.append({'module': module, 'source': pin(source_path),
                           'audit': pin(CONTROL / target['audit_path']),
                           'endpoint_count': len(names[module]),
                           'original_headers_identical': len(selected),
                           'direct_imports': re.findall(r'^import (.+)$', source, re.M),
                           'inherited_closure': sorted(expected_closures[index]),
                           'new_prerequisites': expected_new,
                           'complete_closure_count': target['complete_closure_count']})
assert len(all_names) == len(set(all_names)) == 836

action_path = ORIGINAL / 'next_interval_20104_20167/data/action_bindings.json'
actions = read_json(action_path)['bindings']
assert [row['saved_id'] for row in actions] == list(range(20104, 20168))
binding_source = sources[targets[1]['module']]
global_source = sources[targets[2]['module']]
interface = []
for action in actions:
    sid = action['saved_id']
    j = action['sequence_learned_index']
    index = action['trace_action_index']
    literal = action['lean_action_literal']
    assert j == sid - 19463 and action['global_clause_index'] == sid - 1
    assert divmod(index, 256) == (action['trace_block'], action['index_within_trace_block'])
    assert f'SavedTraceAccess.learnedAction ⟨{j}, by decide⟩ = {literal} := by' in binding_source
    assert f'change (traceBlock{action["trace_block"]:03d}[{action["index_within_trace_block"]}]?).getD (.del #[]) = _' in binding_source
    raw_hints = [int(value.strip()) for value in re.fullmatch(r'\.addRup \d+ #\[.*\] #\[(.*)\]', literal).group(1).split(',')]
    assert [value - 1 for value in raw_hints] == action['sequence_hint_indices']
    expected_indices = '[' + ', '.join(str(value) for value in action['sequence_hint_indices']) + ']'
    assert f'have hi : SavedTraceAssembly.savedHintIndices ⟨{j}, by decide⟩ = {expected_indices} := by' in binding_source
    assert f'exact RupComposition.SavedStep{sid}Direct.saved_local_unsat' in global_source
    interface.append({'saved_action_id': sid, 'learned_ordinal': j, 'trace_action_index': index,
                      'global_clause_index': sid - 1, 'literal_action_sha256': sha(literal.encode()),
                      'raw_hint_to_zero_based_conversion_preserved': True})

aggregate = next(d for d in declarations if d['name'].endswith('.owned_local_claims'))
assert aggregate['header_sha256'] == '9053a54bc6a6f76e2e2fa7d6bb09dfe69d2247f9405fb1af7dc87f432d206ac1'
assert '(j : Fin 11649)' in aggregate['declaration_header_before_assignment']
assert '(hl : 641 ≤ j.val) (hu : j.val < 705)' in aggregate['declaration_header_before_assignment']
assert 'CNF.Unsat' in aggregate['declaration_header_before_assignment']

# Recovery is claimed only if the original exact bytes are reproduced.
interface_record = {'schema': 'p196-existing836-fixed-action-interface-review-v1',
                    'source_projection': pin(action_path), 'rows': interface,
                    'method': 'Compare immutable original action projection with unchanged control source; no LRAT replay, solver, original raw-trace census or proof rederivation.'}
interface_bytes = (json.dumps(interface_record, indent=2) + '\n').encode()
assert len(interface_bytes) == 19836
assert sha(interface_bytes) == '2d78ea892ce6ac8fb0eefb45fe37f30039b4ed1cc6a74dc14c0c820020b5731a'
interface_path = OUT / 'recovered_fixed_action_interface.json'
interface_path.write_bytes(interface_bytes)

result = {
    'schema': 'p196-existing836-recovery-v2-static-contract-verification-v1',
    'status': 'PASSED_DATA_ONLY_IDENTITY_AND_INTERFACE_CHECKS',
    'reviewed_manifest': pin(manifest_path),
    'all_control_files': file_identities,
    'protected_namespace': {'original_pairs': 99, 'additional_pairs': 8, 'total_pairs': 107,
                            'original_map_sha256': restoration['baseline']['original_map_sha256'],
                            'canonical_map': pin(CONTROL / 'accepted_imports107.json'),
                            'pair_identities_unchanged': True, 'target_objects_included': False},
    'closure_evidence': {'local_graph': 'Exact frozen restoration-plan import graph for eight additions, plus existing RupComposition.',
                         'bindings_inventory': pin(generation_path),
                         'live_recursive_source_import_check': 'Statically reviewed in check_three.import_closure; deferred until authorized runtime restoration.'},
    'targets': target_results,
    'total_ordered_distinct_endpoints': 836,
    'total_exact_declaration_headers': 836,
    'audit_checks': 836, 'audit_axiom_prints': 836,
    'action_bindings': {'count': 64, 'saved_action_bounds': [20104, 20167],
                        'learned_ordinal_bounds': [641, 704], 'hint_index_conversion': 'original positive ID minus one',
                        'original_projection': pin(action_path)},
    'aggregate': aggregate,
    'recovered_action_interface': pin(interface_path),
    'old_final_review_body_recovered': False,
    'native_invocations': 0, 'network_requests': 0, 'remote_writes': 0,
    'proof_acceptance': False,
}
result_path = OUT / 'contract_verification.json'
result_path.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
print(json.dumps({'report': pin(result_path), 'recovered_action_interface': pin(interface_path),
                  'endpoints': 836, 'protected_pairs': 107}))
