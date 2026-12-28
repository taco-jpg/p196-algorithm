#!/usr/bin/env python3
"""Read only: bind the accepted Core-plus-Parity closure and current packing source/API before restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'batch31_symbol_eight_parity_packing_0001/first_compile'
MODULE = 'P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightParityPacking0001'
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

def selected(value, path):
    need(type(path) is list and path and
         all(type(key) in (str, int) for key in path),
         'Nonempty exact FULL evidence selector')
    for key in path:
        if type(key) is str:
            need(type(value) is dict and key in value, 'Existing FULL field')
        else:
            need(type(value) is list and 0 <= key < len(value), 'Existing FULL list item')
        value = value[key]
    return value

def require_dependencies(package, plan):
    need(plan['source_api_review_pending'] is False and
         type(plan['source_api_review_sha256']) is str and
         re.fullmatch('[0-9a-f]{64}', plan['source_api_review_sha256']) is not None,
         'Genuine independent source/API review must be bound before restoration')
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
    original = contracts['accepted_native_cnf']
    verification = json.loads(read(package, original['verification']))
    summary = json.loads(read(package, original['canonical_summary']))
    need(binding['schema'] == 'p196-batch31-symbol-eight-parity-packing-0001-first-compile-accepted-import-binding-v1' and
         binding['status'] == 'BOUND_ACCEPTED_CORE_AND_PARITY_IMPORTS' and
         binding['source_api_review_pending'] is False and
         binding['source_commit'] == plan['compile_preparation_commit'] ==
         contracts['source_api']['required_subject_commit'] and
         binding['module'] == MODULE and binding['source_sha256'] == plan['source_sha256'] and
         binding['source_bytes'] == plan['source_bytes'] == 8116,
         'Exact new source and accepted-dependency binding')
    need(contracts['schema'] == 'p196-batch31-symbol-eight-parity-packing-0001-first-compile-acceptance-contracts-v1' and
         contracts['source_api']['required_status'] == source_review['status'] ==
         'PASS_BATCH31_PARITY_PACKING_RANGE_TERMINAL_EXTENSION_SOURCE_API' and
         contracts['source_api']['required_subject_commit'] ==
         plan['compile_preparation_commit'] == 'ea0062934a1f34c80b231044e1d29f873312071f' and
         source_review['source_sha256'] == plan['source_sha256'] and
         source_review['source_git_blob'] == plan['source_git_blob'] and
         source_review['source_bytes'] == plan['source_bytes'], 'Exact generic source/API subject and external Git binding')
    for key, expected in contracts['source_api']['required_fields'].items():
        need(key in source_review and type(source_review[key]) is type(expected) and
             source_review[key] == expected, 'Independent source/API selector: ' + key)
    need(contracts['source_api']['actual_review'] == binding['source_api_review'] ==
         {'path': 'compile_source/independent_source_API_review.json',
          'sha256': plan['source_api_review_sha256'],
          'bytes': (package / 'compile_source/independent_source_API_review.json').stat().st_size},
         'Same genuine source/API evidence descriptor')
    source_review_raw = (package / 'compile_source/independent_source_API_review.json').read_bytes()
    source_review_identity = {'bytes': len(source_review_raw),
        'git_blob': hashlib.sha1(b'blob ' + str(len(source_review_raw)).encode('ascii') + b'\x00' + source_review_raw).hexdigest()}
    root_contract = contracts['Root_source_api']
    root_review = json.loads(read(package, root_contract['actual_review']))
    need(root_contract['accepted_commit'] == plan['Root_source_API_commit'] and
         root_contract['actual_review'] == binding['Root_source_api_review'] ==
         {'path': 'reference/current_Root_source_API_review.json',
          'sha256': plan['Root_source_api_review_sha256'],
          'bytes': (package / 'reference/current_Root_source_API_review.json').stat().st_size},
         'Exact current Root source/API descriptor')
    for key, expected in root_contract['required_fields'].items():
        need(key in root_review and type(root_review[key]) is type(expected) and
             root_review[key] == expected, 'Root source/API selector: ' + key)
    root_review_raw = (package / 'reference/current_Root_source_API_review.json').read_bytes()
    need(contracts['source_API_roles_alias_one_exact_Root_record'] is False and
         binding['source_API_roles_alias_one_exact_Root_record'] is False and
         plan['source_API_roles_alias_one_exact_Root_record'] is False and
         plan['source_API_unique_authority_count'] == 2 and root_review_raw != source_review_raw and
         source_review['schema'] == 'p196.independent.batch31_parity_packing.range_terminal_extension.source_API_review.v1' and
         root_review['schema'] == 'p196.root.symbol8_packing8116.source_API_adoption.v1' and
         source_review['status'] == 'PASS_BATCH31_PARITY_PACKING_RANGE_TERMINAL_EXTENSION_SOURCE_API' and
         root_review['status'] == 'PASS_SOURCE_API_ONLY_UNCOMPILED' and
         root_review['independent_review'] == {
             'sha256': plan['source_api_review_sha256'],
             'git_blob': source_review_identity['git_blob'],
             'bytes': source_review_identity['bytes']} and
         root_review['source'] == {
             'sha256': plan['source_sha256'], 'git_blob': plan['source_git_blob'],
             'bytes': plan['source_bytes']} and
         source_review['source_sha256'] == plan['source_sha256'] and
         source_review['source_git_blob'] == plan['source_git_blob'] and
         source_review['source_bytes'] == plan['source_bytes'] == 8116 and
         root_review['module'] == MODULE and
         root_review['namespace'] == source_review['source_namespace'] ==
         'Agent104.DFASafety.NativeRefinements.Batch31SymbolEightParityPacking0001' and
         source_review['endpoint_count'] == 10 and
         source_review['ordered_endpoints'] == root_review['ordered_endpoints'] == plan['endpoints'] and
         source_review['source_status'] == 'UNCOMPILED' and
         source_review['direct_dependency_bytes'] == root_review['dependency']['source']['bytes'] == 4595 and
         source_review['direct_dependency_sha256'] == root_review['dependency']['source']['sha256'] ==
         'a5d8d977e698224303e03366e1b66fe5db80d5b75b0b451dfbb4a815a545a1cb' and
         root_review['dependency']['source']['git_blob'] == 'dd84a2b550878b19bfc07a942160b669c9a467b9' and
         root_review['dependency']['canonical_source_API_commit'] == '91d4fc4671fef2d1be3a6016f63eea3682027895' and
         source_review['dependency_FULL'] is root_review['dependency']['FULL'] is None and
         source_review['canonical_Core_DFA_binding'] is source_review['actual_physical_terminal_binding'] is False and
         source_review['new_final_labeling_claim'] is source_review['new_Closed_Safe_claim'] is False and
         source_review['independent_input_output_starts'] is source_review['independent_input_output_pair_lists'] is True and
         source_review['center_or_outputCenter_counted'] is False and
         source_review['old_literal_counts_repeated'] is source_review['old_proof_execution'] is False and
         source_review['first_compile_readiness']['prospective_total_imports'] == 14 and
         source_review['first_compile_readiness']['prospective_total_closure'] == 15 and
         source_review['first_compile_readiness']['endpoint_count'] == 10 and
         source_review['first_compile_readiness']['resources'] == {
             'compile_seconds': 120, 'kernel_seconds': 120, 'audit_seconds': 60,
             'memory_gib': 8, 'jobs': 1, 'stack_kib': 262144, 'warnings_fatal': True} and
         root_review['prior_4595_counts_or_proofs_replayed'] == 0 and
         root_review['compiler_calls'] == root_review['kernel_calls'] ==
         root_review['source_evaluations'] == root_review['physical_predicate_calls'] == 0 and
         source_review['compiler_calls'] == source_review['kernel_calls'] ==
         source_review['physical_predicate_calls'] == 0 and
         source_review['full_kernel_acceptance'] is root_review['full_kernel_acceptance'] is False and
         source_review['activation_authorized'] is root_review['pending']['activation_authorized'] is False and
         root_review['global_labeling'] is False and root_review['P196'] == 'UNDECIDED',
         'Exact accepted packing source/API; historical pending dependency is resolved only by the separate genuine FULL import contract')
    publication = contracts['current_publication']
    need(publication == binding['current_publication'] and
         publication['commit'] == plan['compile_preparation_commit'] == plan['source_api_review_commit'] ==
         plan['Root_source_API_commit'] == 'ea0062934a1f34c80b231044e1d29f873312071f' and
         publication['prefix'] == plan['parent_source_prefix'] and publication['source_bundle_files'] == 8 and
         publication['source'] == {'bytes': 8116, 'sha256': plan['source_sha256'], 'git_blob': plan['source_git_blob']} and
         source_review['source_custody']['repository_publication'] is False and
         root_review['pending'] == {'dependency_FULL': None, 'canonical_Core_DFA_binding': False,
                                   'actual_physical_terminal_binding': False, 'activation_authorized': False},
         'Current immutable eight-file Git bundle binds unchanged historical Page source/API receipts')
    parity_contract = contracts['accepted_parity']
    parity_full_raw = read(package, parity_contract['actual_review'])
    parity_full = json.loads(parity_full_raw)
    need(parity_contract['actual_review'] == binding['parity_FULL_review'] ==
         {'path': 'reference/accepted_parity_FULL.json',
          'sha256': plan['parity_FULL_review_sha256'], 'bytes': len(parity_full_raw)} and
         parity_contract['accepted_commit'] == binding['parity_FULL_commit'] ==
         plan['parity_FULL_commit'] and
         re.fullmatch('[0-9a-f]{40}', parity_contract['accepted_commit']) is not None and
         parity_full['schema'] == parity_contract['required_schema'] and
         parity_full['status'] == parity_contract['required_status'] and
         selected(parity_full, parity_contract['full_acceptance_selector']) is True and
         selected(parity_full, parity_contract['module_selector']) ==
         'P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightParity0001',
         'Genuine separately accepted exact Parity FULL; no historical pending receipt substitution')
    need(type(parity_contract['required_selectors']) is list and
         len(parity_contract['required_selectors']) > 0,
         'Concrete current Parity FULL selectors')
    for item in parity_contract['required_selectors']:
        need(set(item) == {'path', 'value'}, 'Exact typed FULL selector descriptor')
        actual = selected(parity_full, item['path'])
        need(type(actual) is type(item['value']) and actual == item['value'],
             'Current accepted Parity FULL field')
    parity_row = parity_contract['accepted_row']
    need(parity_row['module'] == 'P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightParity0001' and
         parity_row['direct_p196_imports'] == ['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core'] and
         parity_row['source'] == 'anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/NativeRefinements/Batch31SymbolEightParity0001.lean' and
         parity_row['object'] == 'anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/NativeRefinements/Batch31SymbolEightParity0001.olean' and
         parity_row['source_bytes'] == 4595 and
         parity_row['source_sha256'] == 'a5d8d977e698224303e03366e1b66fe5db80d5b75b0b451dfbb4a815a545a1cb' and
         parity_row['source_git_blob'] == 'dd84a2b550878b19bfc07a942160b669c9a467b9' and
         parity_row['object_bytes'] == 328512 and
         parity_row['object_sha256'] == 'bd38fc91f8d3ce608fe28808faf12f2ae9d40a521bce1fc92d9ec642a4455a93' and
         parity_row['object_git_blob'] == 'bd8901b10821832c96680968f68100c61940a335',
         'Exact genuine Parity source/object row')
    for role in ('source', 'object'):
        selectors = parity_contract[role + '_identity_selectors']
        need(set(selectors) == {'bytes', 'sha256', 'git_blob'}, 'Complete FULL source/object identity selectors')
        for key in ('bytes', 'sha256', 'git_blob'):
            actual = selected(parity_full, selectors[key])
            expected_value = parity_row[role + '_' + key]
            need(type(actual) is type(expected_value) and actual == expected_value,
                 'FULL binds exact Parity ' + role + ' ' + key)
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
    need(source_inventory['schema'] == 'p196-batch31-symbol-eight-parity-packing-0001-first-compile-import-inventory-v1' and
         source_inventory['status'] == 'FROZEN_14_ACCEPTED_SOURCE_OBJECT_PAIRS' and
         source_inventory['accepted_import_module_count'] == 14 and
         source_inventory['target_closure_module_count'] == 15 and
         source_inventory['pending_import_module_count'] == 0 and
         source_inventory['source_sha256'] == plan['source_sha256'] and
         source_inventory['source_bytes'] == 8116, 'Exact accepted source inventory')
    source_rows = source_inventory['modules']
    rows = inventory['modules']
    original_by_name = {row['module']: row for row in source_rows}
    by_name = {row['module']: row for row in rows}
    custody_by_name = {row['module']: row for row in custody_inventory['modules']}
    need(len(source_rows) == len(original_by_name) == len(rows) == len(by_name) == 14 and
         set(by_name) == set(original_by_name) and
         inventory['accepted_dependency_modules'] == 14 and
         inventory['prospective_total_module_closure'] == 15 and inventory['module'] == MODULE and
         inventory['direct_p196_imports'] == source_inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightParity0001'],
         'Exact fourteen accepted imports and direct Parity dependency')
    pins, accepted_files = {}, {}
    aliases = {row['module']: row for row in inventory['source_path_aliases']}
    need(len(aliases) == 0 and inventory['source_path_aliases'] == binding['source_path_aliases'] == [],
         'All fourteen accepted rows already use their exact canonical runtime paths')
    for name, row in by_name.items():
        source_row = original_by_name[name]
        if name == parity_row['module']:
            need(source_row == parity_row, 'Exact additional Parity FULL custody row')
        else:
            need(name in custody_by_name and source_row == custody_by_name[name],
                 'Exact unchanged Core custody row')
        projected = dict(source_row)
        if name in aliases:
            alias = aliases[name]
            need(alias['source_from'] == source_row['source'] and alias['object_from'] == source_row['object'] and
                 alias['source_sha256'] == source_row['source_sha256'] and
                 alias['object_sha256'] == source_row['object_sha256'], 'Path alias preserves original bytes')
            projected['original_accepted_source_path'] = source_row['source']
            projected['original_accepted_object_path'] = source_row['object']
            projected['source'], projected['object'] = alias['source_to'], alias['object_to']
        need(row == projected, 'Exact accepted source/object row')
        if name == parity_row['module']:
            need(row == parity_row, 'Current Parity source/object is bound by its separate genuine FULL')
        else:
            need(name in verification['source_modules_sha256'] and
                 verification['source_modules_sha256'][name] == row['source_sha256'],
                 'Unchanged Core source is bound by original verification')
        for role in ('source', 'object'):
            path = str(ROOT / relative(row[role]))
            need(path not in accepted_files and type(row[role + '_bytes']) is int and
                 row[role + '_bytes'] > 0 and re.fullmatch('[0-9a-f]{64}', row[role + '_sha256']) is not None,
                 'Unique finite imported source/object descriptor')
            accepted_files[path] = {'path': path, 'sha256': row[role + '_sha256'],
                                    'bytes': row[role + '_bytes']}
        pins[name] = {'source': row['source_sha256'], 'object': row['object_sha256']}
        if name in original['accepted_module_keys']:
            need(row['accepted_module_key'] == original['accepted_module_keys'][name],
                 'Original accepted ClauseRules/ClauseSemantics module key')
    reached, todo = set(), list(inventory['direct_p196_imports'])
    while todo:
        name = todo.pop()
        if name in reached:
            continue
        need(name in by_name, 'Closed exact accepted import graph')
        reached.add(name)
        todo.extend(by_name[name]['direct_p196_imports'])
    need(reached == set(by_name) and MODULE not in reached and pins == binding['accepted_module_pins'],
         'Exact transitive closure without pending target dependency')
    need(import_receipt['schema'] == 'p196-candidate110-seven-cell-accepted-imports-v1' and
         import_receipt['status'] == 'FROZEN_EXACT_ACCEPTED_SOURCE_OBJECT_IMPORTS' and
         import_receipt['accepted_dependency_modules'] == 14 and import_receipt['target_closure_modules'] == 15 and
         len(import_receipt['protected_files']) == 28 and
         {row['path']: row for row in import_receipt['protected_files']} == accepted_files,
         'Exact minimal accepted source/object protection receipt')
    destinations = requirements['destinations']
    contents = requirements['contents']
    protected = inputs['protected_files']
    need(requirements['status'] == 'BOUND_EXACT_ACCEPTED_CORE_AND_PARITY_FULL_INPUTS' and
         requirements['required_paths'] == binding['protected_paths'] == plan['protected_paths'] == 38 and
         requirements['distinct_payloads'] == binding['distinct_payloads'] == len(contents) == 38 and
         len(destinations) == len({row['path'] for row in destinations}) == 38 and
         len(protected) == len({row['path'] for row in protected}) == 38 and
         requirements['accepted_dependencies'] == inputs['dependency_count'] == 14 and
         requirements['target_closure'] == inputs['complete_closure_count'] == 15 and
         inputs['status'] == 'FROZEN_ACCEPTED_IMPORTS_ONLY' and
         requirements['source_api_review_pending'] is inputs['source_api_review_pending'] is False,
         'Exact thirty-eight protected inputs, fourteen imports and current review')
    expected = dict(accepted_files)
    expected[str(ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean')] = {
        'path': str(ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean'),
        'sha256': COMPILER, 'bytes': 8880}
    expected[str(ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker')] = {
        'path': str(ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'),
        'sha256': CHECKER, 'bytes': 154840392}
    evidence_paths = [
        ('accepted_imports.json', 'accepted_imports.json'),
        ('accepted_dependencies/accepted_source_inventory.json', 'reference/accepted_source_inventory.json'),
        ('accepted_dependencies/native_cnf_verification.json', 'reference/native_cnf_verification.json'),
        ('accepted_dependencies/native_cnf_canonical_summary.json', 'reference/native_cnf_canonical_summary.json'),
        ('source_api_review.json', 'compile_source/independent_source_API_review.json'),
        ('source_Root_API_review.json', 'reference/current_Root_source_API_review.json'),
        ('reviewed_input/Batch31SymbolEightParityPacking0001.lean.txt', 'compile_source/Batch31SymbolEightParityPacking0001.lean.txt'),
        ('accepted_dependencies/parity_FULL_acceptance.json', 'reference/accepted_parity_FULL.json')]
    for destination, source in evidence_paths:
        raw = (package / relative(source)).read_bytes()
        path = str(D / relative(destination))
        expected[path] = {'path': path, 'sha256': digest(raw), 'bytes': len(raw)}
    need({row['path']: row for row in protected} == expected and
         {row['path']: {key: row[key] for key in ('path', 'sha256', 'bytes')} for row in destinations} == expected,
         'Exactly twenty-eight pair files, two tools and eight evidence files')
    for row in destinations:
        item = contents[row['content_key']]
        need(item['sha256'] == row['sha256'] == row['content_key'] and item['bytes'] == row['bytes'] and
             item['kind'] in {'git_blob', 'artifact_member', 'runtime_manifest_field'},
             'Exact accepted content descriptor')
    need([row['artifact_id'] for row in requirements['artifacts']] == binding['artifact_ids'] ==
         [17786433755, 17789011542] and requirements['runtime'] == plan['runtime'] and
         requirements['runtime']['compiler_sha256'] == COMPILER and
         requirements['runtime']['checker_sha256'] == CHECKER,
         'Only declared original runtime and common-import artifacts')
    target = ROOT / 'anchored_successor_normalization/native/lean' / (MODULE.replace('.', '/') + '.olean')
    need(str(target) not in expected and all(binding[key] == 0 for key in
         ('old_import_compiles', 'old_proof_replays', 'compiler_calls', 'checker_calls', 'restoration_calls')),
         'No target object or accepted-proof execution in inputs')
    index = pinned_json(package, 'checkout_payload_index.json', plan['checkout_payload_index_sha256'])
    transport = pinned_json(package, 'checkout_transport_contract.json', plan['checkout_transport_contract_sha256'])
    git_rows = {row['sha256']: {'sha256': row['sha256'], 'git_blob': row['blob'], 'bytes': row['bytes']}
                for row in contents.values() if row['kind'] == 'git_blob'}
    need(len(git_rows) == 23 and len(index['entries']) == 23 and
         {row['sha256']: row for row in index['entries']} == git_rows and
         index['git_tree'] == plan['checkout_payload_tree'] == transport['checkout']['git_tree'] and
         transport['checkout']['unique_payloads'] == 23 and
         transport['checkout']['index']['sha256'] == plan['checkout_payload_index_sha256'],
         'Every exact Git input is in the immutable checkout bundle')
    return {'schema': 'p196-batch31-symbol-eight-parity-packing-0001-first-compile-actual-dependency-readback-v1',
            'status': 'PASS_EXACT_ACCEPTED_CORE_AND_PARITY_IMPORT_BINDING',
            'accepted_dependency_modules': 14, 'complete_target_closure': 15,
            'protected_paths': 38, 'accepted_module_pins': pins,
            'source_api_review_sha256': plan['source_api_review_sha256'],
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0,
            'restoration_calls': 0, 'native_enablement': False}
