#!/usr/bin/env python3
"""Read only: bind the unchanged base and three actual FULL dependencies before Bridge restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'native_edge_admission_bridge/first_compile'
MODULE = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeEdgeAdmissionBridge'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def need(value, message):
    if not value:
        raise RuntimeError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False)

def relative(name):
    path = Path(name)
    need(type(name) is str and not path.is_absolute() and path.parts and
         '..' not in path.parts and '\\' not in name and path.as_posix() == name,
         'Canonical package-relative evidence path')
    return path

def read(package, descriptor):
    need(type(descriptor) is dict and set(descriptor) == {'path', 'sha256', 'bytes'} and
         type(descriptor['bytes']) is int and descriptor['bytes'] >= 0 and
         re.fullmatch('[0-9a-f]{64}', descriptor['sha256']) is not None,
         'Actual immutable evidence descriptor required')
    path = package / relative(descriptor['path'])
    need(path.is_file() and not path.is_symlink(), 'Regular original evidence file')
    raw = path.read_bytes()
    need(len(raw) == descriptor['bytes'] and digest(raw) == descriptor['sha256'],
         'Exact original evidence bytes')
    return raw

def pinned_json(package, name, sha):
    need(type(sha) is str and re.fullmatch('[0-9a-f]{64}', sha) is not None,
         'An actual evidence hash is required')
    path = package / relative(name)
    need(path.is_file() and not path.is_symlink(), 'Pinned JSON is a regular file')
    raw = path.read_bytes()
    need(digest(raw) == sha, 'Pinned JSON digest')
    return json.loads(raw)

def require_dependencies(package, plan):
    need(plan['source_api_review_pending'] is False and
         plan['prefix_full_acceptance_pending'] is False and
         plan['additional_full_acceptance_pending'] is False,
         'All genuine source and FULL dependency gates precede restoration')
    binding = pinned_json(package, 'dependency_binding.json', plan['dependency_binding_sha256'])
    contracts = pinned_json(package, 'acceptance_contracts.json', plan['acceptance_contracts_sha256'])
    inventory = pinned_json(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    inputs = pinned_json(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    requirements = pinned_json(package, 'requirements.json', plan['requirements_sha256'])
    import_receipt = pinned_json(package, 'accepted_imports.json', plan['accepted_import_receipt_sha256'])
    source_review = pinned_json(package, 'compile_source/independent_source_API_review.json',
                                plan['source_api_review_sha256'])
    source_inventory = json.loads(read(package, contracts['source_inventory']))
    custody_inventory = json.loads(read(package, contracts['custody_inventory']))
    parent_inputs = json.loads(read(package, contracts['parent_execution_inputs']))
    root_source = json.loads(read(package, contracts['root_source_adoption']))
    need(root_source == source_review and root_source['status'] == 'PASS_NATIVE_EDGE_ADMISSION_BRIDGE_SOURCE_API' and
         root_source['reviewed_commit'] == plan['compile_preparation_commit'] and
         root_source['source_sha256'] == plan['source_sha256'] and root_source['source_bytes'] == 6224 and
         root_source['accepted_import_module_count'] == 30 and root_source['pending_import_module_count'] == 3 and
         root_source['all_import_module_count'] == 33 and root_source['target_closure_module_count'] == 34 and
         root_source['all_checks_pass'] is True,
         'Exact historical source/API scope remains separate from current FULL acceptance')
    need(binding['schema'] == 'p196-native-edge-admission-bridge-accepted-import-binding-v1' and
         binding['status'] == 'BOUND_GENUINE_ALL_REQUIRED_IMPORTS' and
         binding['source_api_review_pending'] is False and binding['pending_full_dependencies'] == 0 and
         binding['source_commit'] == plan['compile_preparation_commit'] ==
         contracts['source_api']['required_subject_commit'] and
         binding['module'] == MODULE and binding['source_sha256'] == plan['source_sha256'] and
         binding['source_bytes'] == plan['source_bytes'] == 6224,
         'Exact target source and current accepted dependency binding')
    need(contracts['schema'] == 'p196-native-edge-admission-bridge-acceptance-contracts-v1' and
         contracts['source_api']['required_status'] == source_review['status'] ==
         'PASS_NATIVE_EDGE_ADMISSION_BRIDGE_SOURCE_API',
         'Exact independent source/API status')
    for key, expected in contracts['source_api']['required_fields'].items():
        need(key in source_review and type(source_review[key]) is type(expected) and
             source_review[key] == expected, 'Independent source/API selector: ' + key)
    need(contracts['source_api']['actual_review'] == binding['source_api_review'] ==
         {'path': 'compile_source/independent_source_API_review.json',
          'sha256': plan['source_api_review_sha256'],
          'bytes': (package / 'compile_source/independent_source_API_review.json').stat().st_size},
         'Same exact source/API descriptor')
    original = contracts['accepted_native_cnf']
    verification = json.loads(read(package, original['verification']))
    summary = json.loads(read(package, original['canonical_summary']))
    need(verification['schema'] == original['report_schema'] == 1 and
         verification['status'] == summary['status'] == 'passed' and
         verification['mode'] == summary['mode'] == 'changed' and
         verification['source_commit'] == summary['source_commit'] == original['source_commit'] and
         verification['requested_build_modules'] == original['requested_build_modules'] and
         set(verification['allowed_axioms']) == set(original['allowed_axioms']) == ALLOWED_AXIOMS and
         verification['errors'] == [], 'Original accepted NativeCNF verification')
    for name in ('rules', 'build', 'kernel_replay', 'axioms'):
        need(verification['phases'][name]['status'] == summary['phases'][name]['status'] == 'passed',
             'Actual accepted NativeCNF phase: ' + name)
    kernel = verification['phases']['kernel_replay']
    need(kernel == summary['phases']['kernel_replay'] and
         kernel['accepted_module_keys'] == original['accepted_module_keys'] and
         kernel['module_count'] == kernel['requested_replay_count'] == original['module_count'] == 2 and
         kernel['incomplete_count'] == kernel['accepted_unchanged_count'] == 0 and
         kernel['errors'] == [] and verification['phases']['rules']['errors'] == [] and
         verification['phases']['build']['returncode'] == 0 and
         verification['phases']['build']['selected_module_count'] == 2 and
         verification['phases']['axioms']['endpoint_entries_checked'] == original['endpoint_count'] == 26 and
         verification['phases']['axioms']['errors'] == [], 'Exact accepted original proof boundary')
    pending_names = [
        'P196.FoldedDFAMonitor.NativeEncodingCompleteness.PrefixAcceptanceContinuation',
        'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSuccessorNormalization',
        'P196.FoldedDFAMonitor.NativeEncodingCompleteness.EdgeAcceptanceContinuation',
    ]
    direct = [
        'P196.FoldedDFAMonitor.NativeEncodingCompleteness.EdgeAcceptanceContinuation',
        'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSuccessorNormalization',
    ]
    need(source_inventory['schema'] == 'p196-native-edge-admission-bridge-import-inventory-v1' and
         source_inventory['status'] == 'SOURCE_ONLY_THREE_PENDING_DEPENDENCIES' and
         source_inventory['accepted_import_module_count'] == 30 and
         source_inventory['pending_import_module_count'] == 3 and
         source_inventory['all_import_module_count'] == 33 and
         source_inventory['target_closure_module_count'] == 34 and
         [row['module'] for row in source_inventory['pending_modules']] == pending_names and
         source_inventory['source']['sha256'] == plan['source_sha256'] and
         source_inventory['source']['bytes'] == 6224,
         'Exact historical thirty accepted plus three pending source records')
    original_by_name = {row['module']: row for row in source_inventory['modules']}
    custody_by_name = {row['module']: row for row in custody_inventory['modules']}
    added = {row['module']: row for row in binding['added_import_records']}
    rows = inventory['modules']
    by_name = {row['module']: row for row in rows}
    need(len(source_inventory['modules']) == len(original_by_name) == 30 and
         len(binding['added_import_records']) == len(added) == 3 and set(added) == set(pending_names) and
         len(rows) == len(by_name) == 33 and set(by_name) == set(original_by_name) | set(added) and
         inventory['accepted_dependency_modules'] == inventory['required_dependency_modules'] == 33 and
         inventory['pending_full_dependency_modules'] == 0 and
         inventory['prospective_total_module_closure'] == 34 and inventory['module'] == MODULE and
         inventory['direct_p196_imports'] == source_inventory['direct_p196_imports'] == direct,
         'Thirty original pairs plus three genuinely accepted additions')
    upgrade = json.loads(read(package, contracts['edge_source_upgrade']))
    edge_repair = json.loads(read(package, contracts['edge_source_repair_review']))
    need(upgrade['schema'] == 'p196-native-edge-admission-bridge-accepted-edge-source-upgrade-v1' and
         upgrade['status'] == 'BOUND_EXACT_REVIEWED_DEPENDENCY_REPAIR_AND_ORIGINAL_FULL' and
         upgrade['module'] == pending_names[2] and
         upgrade['historical_bridge_source_commit'] == plan['compile_preparation_commit'] and
         upgrade['source_repair_review'] == contracts['edge_source_repair_review'] and
         upgrade['root_full_acceptance'] == contracts['edge_full_acceptance'] and
         upgrade['original_strict_receipt'] == contracts['parent_compile_receipt'] and
         upgrade['original_strict_inputs'] == contracts['parent_execution_inputs'] and
         upgrade['source_recompiles'] == upgrade['old_import_compiles'] == upgrade['old_proof_replays'] == 0,
         'Pinned accepted Edge repair bridges the historical pending source to the genuine FULL source')
    need(edge_repair['status'] == 'PASS_NATIVE_EDGE_ACCEPTANCE_CONTINUATION_ELABORATION_REPAIR_SOURCE_API' and
         edge_repair['reviewed_commit'] == upgrade['source_repair_commit'] ==
         '825242ca452427a92a66e5d53842f2c608ed6104' and
         edge_repair['module'] == pending_names[2] and edge_repair['public_statements_unchanged'] is True and
         edge_repair['definitions_unchanged'] is True and edge_repair['all_checks_pass'] is True and
         edge_repair['operation_count'] == edge_repair['substitution_count'] == 2 and
         edge_repair['accepted_import_module_count'] == 31 and edge_repair['pending_import_module_count'] == 0 and
         edge_repair['target_closure_module_count'] == 32,
         'Genuine narrow dependency source/API repair preserves every imported public statement')
    for old_row in source_inventory['pending_modules']:
        row = added[old_row['module']]
        historical_source = old_row['source']
        if old_row['module'] == pending_names[2]:
            need(historical_source == upgrade['historical_edge_source'] and
                 historical_source == {'bytes': edge_repair['original_source_bytes'],
                                       'sha256': edge_repair['original_source_sha256'],
                                       'git_blob': edge_repair['original_source_git_blob']} and
                 upgrade['current_edge_source'] ==
                 {'bytes': edge_repair['source_bytes'], 'sha256': edge_repair['source_sha256'],
                  'git_blob': edge_repair['source_git_blob']} and
                 upgrade['current_edge_object'] ==
                 {'bytes': row['object_bytes'], 'sha256': row['object_sha256'],
                  'git_blob': row['object_git_blob']},
                 'Only the explicitly accepted Edge dependency repair updates a historical pending source')
            historical_source = upgrade['current_edge_source']
        need(row['source_sha256'] == historical_source['sha256'] and
             row['source_bytes'] == historical_source['bytes'] and
             row['source_git_blob'] == historical_source['git_blob'] and
             row['direct_p196_imports'] == old_row['direct_p196_imports'],
             'Every accepted source is exact historical bytes or the pinned public-type-preserving Edge repair')
    aliases = {row['module']: row for row in inventory['source_path_aliases']}
    need(len(aliases) == 2 and inventory['source_path_aliases'] == binding['source_path_aliases'] and
         set(aliases) == {'P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseSemantics',
                         'P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules'},
         'Only the two existing canonical aliases')
    pins, accepted_files = {}, {}
    for name, row in by_name.items():
        is_added = name in added
        source_row = added[name] if is_added else original_by_name[name]
        need(is_added or source_row == custody_by_name[name], 'Exact accepted NativeCNF custody row')
        projected = dict(source_row)
        if name in aliases:
            alias = aliases[name]
            need(alias['source_from'] == source_row['source'] and alias['object_from'] == source_row['object'] and
                 alias['source_sha256'] == source_row['source_sha256'] and
                 alias['object_sha256'] == source_row['object_sha256'], 'Exact existing alias bytes')
            projected['original_accepted_source_path'] = source_row['source']
            projected['original_accepted_object_path'] = source_row['object']
            projected['source'], projected['object'] = alias['source_to'], alias['object_to']
        need(row == projected and (is_added or verification['source_modules_sha256'][name] == row['source_sha256']),
             'Unchanged original pair or actual new accepted pair')
        for role in ('source', 'object'):
            path = str(ROOT / relative(row[role]))
            need(path not in accepted_files and type(row[role + '_bytes']) is int and
                 row[role + '_bytes'] > 0 and re.fullmatch('[0-9a-f]{64}', row[role + '_sha256']) is not None,
                 'Unique finite source/object descriptor')
            accepted_files[path] = {'path': path, 'sha256': row[role + '_sha256'], 'bytes': row[role + '_bytes']}
        pins[name] = {'source': row['source_sha256'], 'object': row['object_sha256']}
        if name in original['accepted_module_keys']:
            need(row['accepted_module_key'] == original['accepted_module_keys'][name],
                 'Original accepted ClauseRules/ClauseSemantics module key')
    reached, todo = set(), list(direct)
    while todo:
        name = todo.pop()
        if name in reached:
            continue
        need(name in by_name, 'Closed exact accepted import graph')
        reached.add(name)
        todo.extend(by_name[name]['direct_p196_imports'])
    need(reached == set(by_name) and MODULE not in reached and pins == binding['accepted_module_pins'],
         'Exact transitive closure with no target imported')
    prefix_report = json.loads(read(package, contracts['prefix_strict_report']))
    prefix_name, native_name, edge_name = pending_names
    prefix_expected = {name: pins[name] for name in list(original_by_name) + [prefix_name]}
    need(prefix_report['complete_closure'] == prefix_expected and
         prefix_report['source_sha256'] == added[prefix_name]['source_sha256'] and
         prefix_report['object_sha256'] == added[prefix_name]['object_sha256'] and
         prefix_report['compile_receipt_sha256'] == added[prefix_name]['strict_compile_receipt_sha256'],
         'The thirty-one common pairs equal the original successful Prefix closure')
    full_gate = pinned_json(package, 'additional_full_gates.json', plan['additional_full_gates_sha256'])
    need(full_gate['full_acceptance_pending'] is False and
         full_gate['status'] == 'BOUND_GENUINE_NATIVE_AND_EDGE_FULL_ACCEPTANCE' and
         [row['module'] for row in full_gate['gates']] == [native_name, edge_name],
         'Exact additional FULL gate already validated by coordinator')
    for row in full_gate['gates']:
        report = json.loads(read(package, row['actual']['official_report']))
        closure = report['complete_closure']
        need(row['object_sha256'] == added[row['module']]['object_sha256'] and
             row['source_sha256'] == added[row['module']]['source_sha256'] and
             row['compile_receipt_sha256'] == added[row['module']]['strict_compile_receipt_sha256'],
             'Same accepted added object and compile receipt')
        need(all(name in pins and pair == pins[name] for name, pair in closure.items()) and
             closure[row['module']] == pins[row['module']] and
             len(closure) == row['target_closure'],
             'All original accepted closure pairs agree in the shared union')
        if row['module'] == edge_name:
            need(set(closure) == set(prefix_expected) | {edge_name},
                 'Exact Edge closure is the common Prefix closure plus Edge')
    need(import_receipt['schema'] == 'p196-native-edge-admission-bridge-accepted-imports-v1' and
         import_receipt['status'] == 'FROZEN_REQUIRED_SOURCE_OBJECT_IMPORTS_ALL_FULL_GATES_REQUIRED' and
         import_receipt['accepted_dependency_modules'] == import_receipt['required_dependency_modules'] == 33 and
         import_receipt['target_closure_modules'] == 34 and
         len(import_receipt['protected_files']) == 66 and
         {row['path']: row for row in import_receipt['protected_files']} == accepted_files,
         'Exact sixty-six accepted source/object files')
    original_inputs = parent_inputs['protected_files']
    need(len(original_inputs) == len({row['path'] for row in original_inputs}) == 81 and
         parent_inputs['source_sha256'] == added[edge_name]['source_sha256'] and
         parent_inputs['dependency_count'] == 31 and parent_inputs['complete_closure_count'] == 32,
         'All eighty-one genuine repaired Edge inputs remain protected')
    parent_receipt = json.loads(read(package, contracts['parent_compile_receipt']))
    original_compile_map = {row['path']: row['sha256'] for row in original_inputs}
    original_compile_map[str(ROOT / relative(added[edge_name]['source']))] = added[edge_name]['source_sha256']
    need(len(original_compile_map) == 82 and parent_receipt['status'] == 'COMPILER_SUCCESS' and
         parent_receipt['returncode'] == 0 and parent_receipt['module'] == edge_name and
         parent_receipt['source_sha256'] == added[edge_name]['source_sha256'] and
         parent_receipt['object_sha256'] == added[edge_name]['object_sha256'] and
         parent_receipt['object_bytes'] == added[edge_name]['object_bytes'] and
         parent_receipt['protected_inputs_before'] == parent_receipt['protected_inputs_after'] == original_compile_map and
         parent_receipt['protected_inputs_unchanged'] is True and
         contracts['parent_compile_receipt']['sha256'] == added[edge_name]['strict_compile_receipt_sha256'],
         'All eighty-two original successful Edge compile protections are exact and preserved')
    expected = {row['path']: row for row in original_inputs}
    for path, item in accepted_files.items():
        need(path not in expected or expected[path] == item, 'Consistent common imported pair')
        expected[path] = item
    evidence_paths = [
        ('accepted_imports.json', 'accepted_imports.json'),
        ('accepted_dependencies/bridge_source_inventory.json', 'source_preparation/import_inventory.json'),
        ('source_api_review.json', 'compile_source/independent_source_API_review.json'),
        ('accepted_dependencies/additional_full_gates.json', 'additional_full_gates.json'),
        ('accepted_dependencies/prefix_full_gate.json', 'prefix_full_gate.json'),
        ('accepted_dependencies/native_full_acceptance.json', 'reference/native_full/root_full_acceptance.json'),
        ('accepted_dependencies/edge_full_acceptance.json', 'reference/edge_full/root_full_acceptance.json'),
        ('accepted_dependencies/edge_dependency_upgrade.json', 'edge_dependency_upgrade.json'),
    ]
    for destination, source in evidence_paths:
        raw = (package / relative(source)).read_bytes()
        path = str(D / relative(destination))
        need(path not in expected, 'Disjoint new protection path')
        expected[path] = {'path': path, 'sha256': digest(raw), 'bytes': len(raw)}
    destinations, contents, protected = requirements['destinations'], requirements['contents'], inputs['protected_files']
    need(len(expected) == 93 and
         len(destinations) == len({row['path'] for row in destinations}) == len(expected) and
         len(protected) == len({row['path'] for row in protected}) == len(expected) and
         requirements['required_paths'] == binding['protected_paths'] == plan['protected_paths'] == len(expected) and
         {row['path']: row for row in protected} == expected and
         {row['path']: {key: row[key] for key in ('path', 'sha256', 'bytes')} for row in destinations} == expected,
         'Exactly the eighty-one retained Edge inputs, all accepted pairs and eight new evidence files')
    need(set(contents) == {row['sha256'] for row in expected.values()} and
         requirements['distinct_payloads'] == binding['distinct_payloads'] == len(contents) and
         requirements['accepted_dependencies'] == requirements['required_dependencies'] == inputs['dependency_count'] == 33 and
         requirements['target_closure'] == inputs['complete_closure_count'] == 34 and
         inputs['status'] == 'FROZEN_REQUIRED_IMPORT_BYTES_ALL_FULL_GATES_REQUIRED' and
         requirements['source_api_review_pending'] is inputs['source_api_review_pending'] is False,
         'Exact complete protected payload scope with no hidden contents')
    for row in destinations:
        item = contents[row['content_key']]
        need(item['sha256'] == row['sha256'] == row['content_key'] and item['bytes'] == row['bytes'] and
             item['kind'] in {'git_blob', 'artifact_member', 'runtime_manifest_field'},
             'Exact original content descriptor')
    need([row['artifact_id'] for row in requirements['artifacts']] == binding['artifact_ids'] ==
         [17786433755, 17789011542] and requirements['runtime'] == plan['runtime'] and
         requirements['runtime']['compiler_sha256'] == COMPILER and
         requirements['runtime']['checker_sha256'] == CHECKER,
         'The same original runtime and common imports only')
    target = ROOT / 'anchored_successor_normalization/native/lean' / (MODULE.replace('.', '/') + '.olean')
    need(str(target) not in expected and all(binding[key] == 0 for key in
         ('old_import_compiles', 'old_proof_replays', 'compiler_calls', 'checker_calls', 'restoration_calls')),
         'No target object or accepted proof execution')
    index = pinned_json(package, 'checkout_payload_index.json', plan['checkout_payload_index_sha256'])
    transport = pinned_json(package, 'checkout_transport_contract.json', plan['checkout_transport_contract_sha256'])
    git_rows = {row['sha256']: {'sha256': row['sha256'], 'git_blob': row['blob'], 'bytes': row['bytes']}
                for row in contents.values() if row['kind'] == 'git_blob'}
    need(len(git_rows) == len(index['entries']) == plan['checkout_payload_count'] and
         {row['sha256']: row for row in index['entries']} == git_rows and
         index['git_tree'] == plan['checkout_payload_tree'] == transport['checkout']['git_tree'] and
         transport['checkout']['unique_payloads'] == plan['checkout_payload_count'] and
         transport['checkout']['index']['sha256'] == plan['checkout_payload_index_sha256'],
         'Every exact Git input appears once in the immutable checkout bundle')
    return {'schema': 'p196-native-edge-admission-bridge-actual-dependency-readback-v1',
            'status': 'PASS_EXACT_ACCEPTED_BASE_PREFIX_NATIVE_EDGE_FULL_IMPORT_BINDING',
            'accepted_dependency_modules': 33, 'complete_target_closure': 34,
            'protected_paths': len(expected), 'accepted_module_pins': pins,
            'source_api_review_sha256': plan['source_api_review_sha256'],
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0,
            'restoration_calls': 0, 'native_enablement': False}
