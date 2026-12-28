#!/usr/bin/env python3
"""Read only: bind the accepted Core closure before generic-register restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'nine_alias_prefix_refinement_0001/elaboration_repair1/first_compile'
MODULE = 'P196.FoldedDFAMonitor.NativeRefinements.NineAliasPrefixRefinement0001'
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
    need(binding['schema'] == 'p196-nine-alias-prefix-refinement-0001-accepted-import-binding-v1' and
         binding['status'] == 'BOUND_ACCEPTED_CORE_PREFIX_AND_ADAPTIVE_FULL_IMPORTS' and
         binding['source_api_review_pending'] is False and
         binding['source_commit'] == plan['compile_preparation_commit'] ==
         contracts['source_api']['required_subject_commit'] and
         binding['module'] == MODULE and binding['source_sha256'] == plan['source_sha256'] and
         binding['source_bytes'] == plan['source_bytes'] == 16919,
         'Exact new source and accepted-dependency binding')
    need(contracts['schema'] == 'p196-nine-alias-prefix-refinement-0001-acceptance-contracts-v1' and
         contracts['source_api']['required_status'] == source_review['status'] ==
         'PASS_NINE_ALIAS_PREFIX_REFINEMENT_FIN_NORMALIZATION_REPAIR1_SOURCE_API' and
         contracts['source_api']['target_selector'] == binding['source_api_target_selector'] == '$' and
         source_review['schema'] == 'p196.independent.nine_alias_prefix_refinement.fin_normalization_repair1.source_API.v1' and
         source_review['reviewed_commit'] == plan['compile_preparation_commit'] and
         source_review['module'] == MODULE and source_review['namespace'] == plan['namespace'] and
         source_review['source_sha256'] == plan['source_sha256'] and
         source_review['source_bytes'] == plan['source_bytes'] and
         source_review['source_git_blob'] == plan['source_git_blob'] and
         source_review['source_status'] == 'UNCOMPILED' and
         source_review['full_kernel_acceptance'] is False and source_review['execution_authorized'] is False and
         source_review['endpoints'] == plan['endpoints'] and source_review['endpoint_count'] == 5 and
         source_review['accepted_dependencies'] == 15 and source_review['target_closure'] == 16 and
         source_review['pending_FULL_dependencies'] == 0 and
         source_review['normalization_sites'] == 19 and source_review['imports_unchanged'] is True and
         source_review['all_definitions_unchanged'] is True and
         source_review['all_theorem_statements_unchanged'] is True and
         source_review['actual_old_original_closed'] is True and
         source_review['actual_old_decoder_closed'] is True and source_review['actual_old_observer_closed'] is True and
         source_review['P196'] == 'UNRESOLVED',
         'Exact independent current nineteen-site Fin normalization repair API and closed old failure')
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
    root_review_raw = read(package, root_contract['actual_review'])
    need(root_review['schema'] == 'p196.root.nine_alias_prefix_refinement0001.fin_normalization_repair1.source_API_adoption.v1' and
         root_review['status'] == 'PASS_ROOT_NINE_ALIAS_PREFIX_REFINEMENT0001_FIN_NORMALIZATION_REPAIR1_SOURCE_API' and
         root_review['source']['commit'] == plan['compile_preparation_commit'] and
         root_review['source']['sha256'] == plan['source_sha256'] and
         root_review['source']['bytes'] == plan['source_bytes'] and
         root_review['source']['git_blob'] == plan['source_git_blob'] and
         root_review['module'] == MODULE and root_review['namespace'] == plan['namespace'] and
         root_review['source_status'] == 'UNCOMPILED' and root_review['actual_object'] is None and
         root_review['accepted_dependencies'] == 15 and root_review['target_closure'] == 16 and
         root_review['pending_FULL_dependencies'] == 0 and
         root_review['endpoints'] == plan['endpoints'] and root_review['endpoint_count'] == 5 and
         root_review['peer_publication']['commit'] == plan['source_api_review_commit'] and
         root_review['peer_review']['sha256'] == plan['source_api_review_sha256'] and
         root_review['peer_review']['bytes'] == source_review_identity['bytes'] and
         root_review['peer_review']['git_blob'] == source_review_identity['git_blob'] and
         root_review['normalization_sites'] == 19 and root_review['all_definitions_unchanged'] is True and
         root_review['all_theorem_statements_unchanged'] is True and
         root_review['old_scope_permanently_closed'] is True and
         root_review['old_original_requests'] == root_review['old_observer_invocations'] ==
         root_review['old_decoder_invocations'] == 1 and
         root_review['full_kernel_acceptance'] is False and root_review['execution_authorized'] is False and
         root_review_raw != source_review_raw and
         contracts['single_source_API_authority'] == {
             'authority_count': 2, 'aliases_one_exact_record': False, 'second_reviewer_claimed': True} and
         binding['source_API_authority_count'] == 2 and binding['source_API_roles_alias'] is False,
         'Distinct current independent repair API and genuine Root repair adoption; old failed scope stays closed')
    prefix_contract = contracts['Prefix_FULL']
    prefix_full = json.loads(read(package, prefix_contract['actual_review']))
    need(prefix_contract['accepted_commit'] == binding['Prefix_FULL_commit'] == plan['Prefix_FULL_commit'] and
         prefix_contract['actual_review'] == binding['Prefix_FULL_review'] and
         prefix_contract['actual_review']['sha256'] == plan['Prefix_FULL_acceptance_sha256'] and
         prefix_full['schema'] == 'p196.root.persistent_prefix_register0001.repair1.full_acceptance.v1' and
         prefix_full['status'] == 'FULL' and prefix_full['full_kernel_acceptance'] is True and
         prefix_full['module'] == 'P196.FoldedDFAMonitor.NativeRefinements.PersistentPrefixRegister0001' and
         prefix_full['source'] == prefix_contract['source'] and prefix_full['source']['bytes'] == 7545 and
         prefix_full['object'] == prefix_contract['object'] and prefix_full['object']['bytes'] == 344744 and
         prefix_full['compile']['returncode'] == prefix_full['same_object_kernel']['returncode'] ==
         prefix_full['fresh_imported_axiom_audit']['returncode'] == 0 and
         prefix_full['accepted_dependencies'] == 13 and prefix_full['total_closure'] == 14 and
         prefix_full['fresh_imported_axiom_audit']['endpoint_count'] == 5 and
         prefix_full['original_scope'] == {'original_requests': 1, 'decoder_invocations': 1,
             'archive_requests': 0, 'permanently_closed': True},
         'Genuine accepted current Prefix7545 source/object and closed original FULL custody')
    for key, expected in prefix_contract['required_fields'].items():
        need(key in prefix_full and type(prefix_full[key]) is type(expected) and
             prefix_full[key] == expected, 'Prefix FULL selector: ' + key)
    adaptive_contract = contracts['Adaptive_FULL']
    adaptive_full = json.loads(read(package, adaptive_contract['actual_review']))
    need(adaptive_contract['accepted_commit'] == binding['Adaptive_FULL_commit'] == plan['Adaptive_FULL_commit'] and
         adaptive_contract['actual_review'] == binding['Adaptive_FULL_review'] and
         adaptive_contract['actual_review']['sha256'] == plan['Adaptive_FULL_acceptance_sha256'] and
         adaptive_full['schema'] == 'p196.root.adaptive_third_prefix_register0001.repair2.FULL_acceptance.v1' and
         adaptive_full['status'] == 'ACCEPTED_FULL_ORIGINAL_STRICT_COMPILE_SAME_OBJECT_KERNEL_AND_FRESH_AXIOM_AUDIT' and
         adaptive_full['full_kernel_acceptance'] is True and
         adaptive_full['module'] == 'P196.FoldedDFAMonitor.NativeRefinements.AdaptiveThirdPrefixRegister0001' and
         {'bytes': adaptive_full['source_bytes'], 'sha256': adaptive_full['source_sha256'],
          'git_blob': adaptive_full['source_git_blob']} == adaptive_contract['source'] and
         {'bytes': adaptive_full['object_bytes'], 'sha256': adaptive_full['object_sha256'],
          'git_blob': adaptive_full['object_git_blob']} == adaptive_contract['object'] and
         adaptive_full['source_bytes'] == 12036 and adaptive_full['object_bytes'] == 359040 and
         adaptive_full['actual_compiler']['returncode'] == adaptive_full['actual_kernel']['returncode'] ==
         adaptive_full['actual_fresh_axiom_audit']['returncode'] == 0 and
         adaptive_full['accepted_imports'] == 14 and adaptive_full['total_closure'] == 15 and
         adaptive_full['endpoint_count'] == adaptive_full['fresh_endpoint_audits'] == 5 and
         adaptive_full['new_target_compilations'] == adaptive_full['same_object_kernel_replays'] ==
         adaptive_full['fresh_imported_axiom_audits'] == 1 and
         adaptive_full['accepted_import_compiles'] == adaptive_full['source_recompiles'] == adaptive_full['old_proof_replays'] == 0 and
         adaptive_full['original_requests'] == adaptive_full['decoder_invocations'] == 1 and
         adaptive_full['archive_requests'] == 0 and adaptive_full['original_and_decoder_permanently_closed'] is True and
         root_review['accepted_dependencies'] == source_review['accepted_dependencies'] == 15 and
         root_review['target_closure'] == source_review['target_closure'] == 16 and
         root_review['pending_FULL_dependencies'] == source_review['pending_FULL_dependencies'] == 0 and
         plan['Adaptive_FULL_commit'] == adaptive_contract['accepted_commit'] and
         plan['Prefix_FULL_commit'] == prefix_contract['accepted_commit'],
         'Exact current Adaptive12036 FULL source/object, prerequisite lineage and closed original custody')
    for key, expected in adaptive_contract['required_fields'].items():
        need(key in adaptive_full and type(adaptive_full[key]) is type(expected) and
             adaptive_full[key] == expected, 'Adaptive FULL selector: ' + key)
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
    need(source_inventory['schema'] == 'p196-nine-alias-prefix-refinement-0001-import-inventory-v1' and
         source_inventory['accepted_import_module_count'] == 15 and
         source_inventory['target_closure_module_count'] == 16 and
         source_inventory['pending_import_module_count'] == 0 and
         source_inventory['source_sha256'] == plan['source_sha256'] and
         source_inventory['source_bytes'] == 16919, 'Exact accepted source inventory')
    source_rows = source_inventory['modules']
    rows = inventory['modules']
    original_by_name = {row['module']: row for row in source_rows}
    by_name = {row['module']: row for row in rows}
    custody_by_name = {row['module']: row for row in custody_inventory['modules']}
    need(len(source_rows) == len(original_by_name) == len(rows) == len(by_name) == 15 and
         set(by_name) == set(original_by_name) and
         inventory['accepted_dependency_modules'] == 15 and
         inventory['prospective_total_module_closure'] == 16 and inventory['module'] == MODULE and
         inventory['direct_p196_imports'] == source_inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.NativeRefinements.AdaptiveThirdPrefixRegister0001'],
         'Exact fifteen accepted imports and direct Adaptive dependency')
    pins, accepted_files = {}, {}
    aliases = {row['module']: row for row in inventory['source_path_aliases']}
    need(len(aliases) == 0 and inventory['source_path_aliases'] == binding['source_path_aliases'] == [],
         'All fifteen accepted rows use exact canonical runtime paths')
    for name, row in by_name.items():
        source_row = original_by_name[name]
        if name == prefix_full['module']:
            need(source_row == prefix_contract['accepted_row'] and
                 source_row['source_sha256'] == prefix_full['source']['sha256'] and
                 source_row['source_bytes'] == prefix_full['source']['bytes'] and
                 source_row['source_git_blob'] == prefix_full['source']['git_blob'] and
                 source_row['object_sha256'] == prefix_full['object']['sha256'] and
                 source_row['object_bytes'] == prefix_full['object']['bytes'] and
                 source_row['object_git_blob'] == prefix_full['object']['git_blob'],
                 'Additional genuine FULL Prefix source/object pair')
        elif name == adaptive_full['module']:
            need(source_row == adaptive_contract['accepted_row'] and
                 source_row['source_sha256'] == adaptive_full['source_sha256'] and
                 source_row['source_bytes'] == adaptive_full['source_bytes'] and
                 source_row['source_git_blob'] == adaptive_full['source_git_blob'] and
                 source_row['object_sha256'] == adaptive_full['object_sha256'] and
                 source_row['object_bytes'] == adaptive_full['object_bytes'] and
                 source_row['object_git_blob'] == adaptive_full['object_git_blob'],
                 'Additional genuine FULL Adaptive source/object pair')
        else:
            need(source_row == custody_by_name[name], 'Exact unchanged accepted custody row')
        projected = dict(source_row)
        if name in aliases:
            alias = aliases[name]
            need(alias['source_from'] == source_row['source'] and alias['object_from'] == source_row['object'] and
                 alias['source_sha256'] == source_row['source_sha256'] and
                 alias['object_sha256'] == source_row['object_sha256'], 'Path alias preserves original bytes')
            projected['original_accepted_source_path'] = source_row['source']
            projected['original_accepted_object_path'] = source_row['object']
            projected['source'], projected['object'] = alias['source_to'], alias['object_to']
        need(row == projected and
             (name in {prefix_full['module'], adaptive_full['module']} or verification['source_modules_sha256'][name] == row['source_sha256']),
             'Accepted source/object row bound to its genuine original verification or additional Prefix FULL')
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
    need(import_receipt['schema'] == 'p196-nine-alias-prefix-refinement-0001-accepted-imports-v1' and
         import_receipt['status'] == 'FROZEN_EXACT_ACCEPTED_SOURCE_OBJECT_IMPORTS' and
         import_receipt['accepted_dependency_modules'] == 15 and import_receipt['target_closure_modules'] == 16 and
         len(import_receipt['protected_files']) == 30 and
         {row['path']: row for row in import_receipt['protected_files']} == accepted_files,
         'Exact minimal accepted source/object protection receipt')
    destinations = requirements['destinations']
    contents = requirements['contents']
    protected = inputs['protected_files']
    need(requirements['required_paths'] == binding['protected_paths'] == plan['protected_paths'] == 41 and
         requirements['distinct_payloads'] == binding['distinct_payloads'] == len(contents) == 41 and
         len(destinations) == len({row['path'] for row in destinations}) == 41 and
         len(protected) == len({row['path'] for row in protected}) == 41 and
         requirements['accepted_dependencies'] == inputs['dependency_count'] == 15 and
         requirements['target_closure'] == inputs['complete_closure_count'] == 16 and
         inputs['status'] == 'FROZEN_ACCEPTED_IMPORTS_ONLY' and
         requirements['source_api_review_pending'] is inputs['source_api_review_pending'] is False,
         'Exact forty-one protected inputs, fifteen FULL imports and current review')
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
        ('reviewed_input/NineAliasPrefixRefinement0001.lean.txt', 'compile_source/NineAliasPrefixRefinement0001.lean.txt'),
        ('accepted_dependencies/PersistentPrefix_FULL_acceptance.json', 'reference/PersistentPrefix_FULL_acceptance.json'),
        ('accepted_dependencies/AdaptiveThird_FULL_acceptance.json', 'reference/AdaptiveThird_FULL_acceptance.json')]
    for destination, source in evidence_paths:
        raw = (package / relative(source)).read_bytes()
        path = str(D / relative(destination))
        expected[path] = {'path': path, 'sha256': digest(raw), 'bytes': len(raw)}
    need({row['path']: row for row in protected} == expected and
         {row['path']: {key: row[key] for key in ('path', 'sha256', 'bytes')} for row in destinations} == expected,
         'Exactly thirty pair files, two tools and nine evidence files')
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
    need(len(git_rows) == 26 and len(index['entries']) == 26 and
         {row['sha256']: row for row in index['entries']} == git_rows and
         index['git_tree'] == plan['checkout_payload_tree'] == transport['checkout']['git_tree'] and
         transport['checkout']['unique_payloads'] == 26 and
         transport['checkout']['index']['sha256'] == plan['checkout_payload_index_sha256'],
         'Every exact Git input is in the immutable checkout bundle')
    return {'schema': 'p196-nine-alias-prefix-refinement-0001-actual-dependency-readback-v1',
            'status': 'PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING',
            'accepted_dependency_modules': 15, 'complete_target_closure': 16,
            'protected_paths': 41, 'accepted_module_pins': pins,
            'source_api_review_sha256': plan['source_api_review_sha256'],
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0,
            'restoration_calls': 0, 'native_enablement': False}
