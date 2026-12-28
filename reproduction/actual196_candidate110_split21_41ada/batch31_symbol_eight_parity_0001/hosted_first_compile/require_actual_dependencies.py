#!/usr/bin/env python3
"""Read only: bind the accepted Core closure and current generic parity source/API before restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'batch31_symbol_eight_parity_0001/first_compile'
MODULE = 'P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightParity0001'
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
    need(binding['schema'] == 'p196-batch31-symbol-eight-parity-0001-first-compile-accepted-import-binding-v1' and
         binding['status'] == 'BOUND_ACCEPTED_CORE_IMPORTS' and
         binding['source_api_review_pending'] is False and
         binding['source_commit'] == plan['compile_preparation_commit'] ==
         contracts['source_api']['required_subject_commit'] and
         binding['module'] == MODULE and binding['source_sha256'] == plan['source_sha256'] and
         binding['source_bytes'] == plan['source_bytes'] == 4595,
         'Exact new source and accepted-dependency binding')
    need(contracts['schema'] == 'p196-batch31-symbol-eight-parity-0001-first-compile-acceptance-contracts-v1' and
         contracts['source_api']['required_status'] == source_review['status'] ==
         'PASS_BATCH31_SYMBOL_EIGHT_PARITY_SOURCE_API' and
         contracts['source_api']['required_subject_commit'] ==
         plan['compile_preparation_commit'] == '91d4fc4671fef2d1be3a6016f63eea3682027895' and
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
         source_review['schema'] == 'p196.independent.batch31_symbol8_parity.source_API_review.v1' and
         root_review['schema'] == 'p196.root.batch31_symbol8_parity.source_API_adoption.v1' and
         source_review['status'] == 'PASS_BATCH31_SYMBOL_EIGHT_PARITY_SOURCE_API' and
         root_review['status'] == 'PASS_ROOT_GENERIC_SOURCE_API_AND_IMMUTABLE_WITNESS_BINDING' and
         root_review['peer_review']['sha256'] == plan['source_api_review_sha256'] and
         root_review['peer_review']['git_blob'] == source_review_identity['git_blob'] and
         root_review['peer_review']['bytes'] == source_review_identity['bytes'] and
         root_review['source']['sha256'] == source_review['source_sha256'] == plan['source_sha256'] and
         root_review['source']['git_blob'] == source_review['source_git_blob'] == plan['source_git_blob'] and
         root_review['source']['bytes'] == source_review['source_bytes'] == plan['source_bytes'] == 4595 and
         source_review['namespace'] == 'Agent104.DFASafety.NativeRefinements.Batch31SymbolEightParity0001' and
         source_review['endpoint_count'] == 4 and source_review['endpoints'] == plan['endpoints'] and
         root_review['peer_consumer']['required_review_fields']['endpoints'] == plan['endpoints'] and
         root_review['generic_source_API_accepted'] is True and
         root_review['immutable_witness_binding']['pairs'] == 4 and
         root_review['immutable_witness_binding']['counts_recomputed'] is False and
         source_review['arbitrary_base_type'] is source_review['arbitrary_Nat_labels'] is
         source_review['arbitrary_initial_register'] is True and
         source_review['canonical_acceptance_theorem_asserted'] is source_review['new_labeling_constructed'] is
         source_review['Closed_Safe_proved'] is source_review['seed_claim'] is source_review['P196_claim'] is False and
         source_review['proof_status'] == root_review['proof_status'] == 'UNCOMPILED' and
         source_review['proposed_imports'] == 13 and source_review['proposed_closure'] == 14 and
         source_review['proposed_compile_seconds'] == source_review['proposed_kernel_seconds'] == 120 and
         source_review['proposed_audit_seconds'] == 60 and
         source_review['literal_counts_recomputed'] == source_review['physical_predicate_calls'] == 0 and
         root_review['compiler_calls'] == root_review['source_proof_evaluations'] == root_review['physical_calls'] == 0 and
         source_review['compiler_calls'] == source_review['kernel_calls'] == 0 and
         root_review['actual'] is None and source_review['full_kernel_acceptance'] is False and
         root_review['activation_authorized'] is source_review['activation_authorized'] is False,
         'Exact accepted generic parity source/API and immutable witness, without canonical labeling or proof claims')
    publication = contracts['current_publication']
    need(publication == binding['current_publication'] and
         publication['commit'] == plan['compile_preparation_commit'] == plan['source_api_review_commit'] ==
         plan['Root_source_API_commit'] == '91d4fc4671fef2d1be3a6016f63eea3682027895' and
         publication['prefix'] == plan['parent_source_prefix'] and publication['source_bundle_files'] == 7 and
         publication['source'] == {'bytes': 4595, 'sha256': plan['source_sha256'], 'git_blob': plan['source_git_blob']} and
         root_review['publication_status'] == 'PAGE_ONLY_GIT_PENDING' and
         root_review['exact_restoration_inventory_frozen'] is False,
         'Actual immutable Git publication binds unchanged historical Page receipts; current Core inventory is separate')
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
    need(source_inventory['schema'] == 'p196-batch31-symbol-eight-parity-0001-first-compile-import-inventory-v1' and
         source_inventory['accepted_import_module_count'] == 13 and
         source_inventory['target_closure_module_count'] == 14 and
         source_inventory['pending_import_module_count'] == 0 and
         source_inventory['source_sha256'] == plan['source_sha256'] and
         source_inventory['source_bytes'] == 4595, 'Exact accepted source inventory')
    source_rows = source_inventory['modules']
    rows = inventory['modules']
    original_by_name = {row['module']: row for row in source_rows}
    by_name = {row['module']: row for row in rows}
    custody_by_name = {row['module']: row for row in custody_inventory['modules']}
    need(len(source_rows) == len(original_by_name) == len(rows) == len(by_name) == 13 and
         set(by_name) == set(original_by_name) and
         inventory['accepted_dependency_modules'] == 13 and
         inventory['prospective_total_module_closure'] == 14 and inventory['module'] == MODULE and
         inventory['direct_p196_imports'] == source_inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core'],
         'Exact thirteen accepted imports and direct Core dependency')
    pins, accepted_files = {}, {}
    aliases = {row['module']: row for row in inventory['source_path_aliases']}
    need(len(aliases) == 0 and inventory['source_path_aliases'] == binding['source_path_aliases'] == [],
         'All thirteen accepted rows already use their exact canonical runtime paths')
    for name, row in by_name.items():
        source_row = original_by_name[name]
        need(source_row == custody_by_name[name], 'Exact accepted custody row')
        projected = dict(source_row)
        if name in aliases:
            alias = aliases[name]
            need(alias['source_from'] == source_row['source'] and alias['object_from'] == source_row['object'] and
                 alias['source_sha256'] == source_row['source_sha256'] and
                 alias['object_sha256'] == source_row['object_sha256'], 'Path alias preserves original bytes')
            projected['original_accepted_source_path'] = source_row['source']
            projected['original_accepted_object_path'] = source_row['object']
            projected['source'], projected['object'] = alias['source_to'], alias['object_to']
        need(row == projected and verification['source_modules_sha256'][name] == row['source_sha256'],
             'Accepted source/object row and original verification source')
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
         import_receipt['accepted_dependency_modules'] == 13 and import_receipt['target_closure_modules'] == 14 and
         len(import_receipt['protected_files']) == 26 and
         {row['path']: row for row in import_receipt['protected_files']} == accepted_files,
         'Exact minimal accepted source/object protection receipt')
    destinations = requirements['destinations']
    contents = requirements['contents']
    protected = inputs['protected_files']
    need(requirements['required_paths'] == binding['protected_paths'] == plan['protected_paths'] == 35 and
         requirements['distinct_payloads'] == binding['distinct_payloads'] == len(contents) == 35 and
         len(destinations) == len({row['path'] for row in destinations}) == 35 and
         len(protected) == len({row['path'] for row in protected}) == 35 and
         requirements['accepted_dependencies'] == inputs['dependency_count'] == 13 and
         requirements['target_closure'] == inputs['complete_closure_count'] == 14 and
         inputs['status'] == 'FROZEN_ACCEPTED_IMPORTS_ONLY' and
         requirements['source_api_review_pending'] is inputs['source_api_review_pending'] is False,
         'Exact thirty-five protected inputs, thirteen imports and fresh review')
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
        ('reviewed_input/Batch31SymbolEightParity0001.lean.txt', 'compile_source/Batch31SymbolEightParity0001.lean.txt')]
    for destination, source in evidence_paths:
        raw = (package / relative(source)).read_bytes()
        path = str(D / relative(destination))
        expected[path] = {'path': path, 'sha256': digest(raw), 'bytes': len(raw)}
    need({row['path']: row for row in protected} == expected and
         {row['path']: {key: row[key] for key in ('path', 'sha256', 'bytes')} for row in destinations} == expected,
         'Exactly twenty-six pair files, two tools and seven evidence files')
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
    need(len(git_rows) == 20 and len(index['entries']) == 20 and
         {row['sha256']: row for row in index['entries']} == git_rows and
         index['git_tree'] == plan['checkout_payload_tree'] == transport['checkout']['git_tree'] and
         transport['checkout']['unique_payloads'] == 20 and
         transport['checkout']['index']['sha256'] == plan['checkout_payload_index_sha256'],
         'Every exact Git input is in the immutable checkout bundle')
    return {'schema': 'p196-batch31-symbol-eight-parity-0001-first-compile-actual-dependency-readback-v1',
            'status': 'PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING',
            'accepted_dependency_modules': 13, 'complete_target_closure': 14,
            'protected_paths': 35, 'accepted_module_pins': pins,
            'source_api_review_sha256': plan['source_api_review_sha256'],
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0,
            'restoration_calls': 0, 'native_enablement': False}
