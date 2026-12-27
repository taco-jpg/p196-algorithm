#!/usr/bin/env python3
"""Read only: bind the accepted Core closure before Rolling memory restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'rolling_pair_residue_memory32_0001/elaboration_repair1_compile'
MODULE = 'P196.FoldedDFAMonitor.NativeRefinements.RollingPairResidueMemory32_0001'
ADDITIONAL_MODULE = 'P196.FoldedDFAMonitor.NativeRefinements.RollingPairResidueMemory0001'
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


def typed_equal(left, right):
    if type(left) is not type(right):
        return False
    if isinstance(left, dict):
        return set(left) == set(right) and all(typed_equal(left[k], right[k]) for k in left)
    if isinstance(left, list):
        return len(left) == len(right) and all(typed_equal(a, b) for a, b in zip(left, right))
    return left == right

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
    need(binding['schema'] == 'p196-rolling-pair-residue-memory32-0001-first-compile-accepted-import-binding-v1' and
         binding['status'] == 'BOUND_ACCEPTED_CORE_AND_GENERIC16_FULL_IMPORTS' and
         binding['source_api_review_pending'] is False and
         binding['source_commit'] == plan['compile_preparation_commit'] ==
         contracts['source_api']['required_subject_commit'] and
         binding['module'] == MODULE and binding['source_sha256'] == plan['source_sha256'] and
         binding['source_bytes'] == plan['source_bytes'] == 9337,
         'Exact new source and accepted-dependency binding')
    need(contracts['schema'] == 'p196-rolling-pair-residue-memory32-0001-first-compile-acceptance-contracts-v1' and
         contracts['source_api']['required_status'] == source_review['status'] ==
         'PASS_STRUCTURAL32_TAG_START_UNFOLD_ELABORATION_REPAIR1_SOURCE_API' and
         source_review.get('reviewed_commit', source_review.get('source_commit')) ==
         plan['compile_preparation_commit'], 'Exact independent source/API subject')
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
    need(root_review['source_commit'] == plan['compile_preparation_commit'] and
         root_review['source']['sha256'] == plan['source_sha256'] and
         root_review['Root_adoption']['independent_review']['commit'] == plan['source_api_review_commit'] and
         root_review['Root_adoption']['independent_record']['sha256'] == plan['source_api_review_sha256'] and
         root_review['Root_adoption']['independent_record']['git_blob'] == source_review_identity['git_blob'] and
         root_review['Root_adoption']['independent_record']['bytes'] == source_review_identity['bytes'] and
         root_review['source']['git_blob'] == plan['source_git_blob'] and
         root_review['source']['bytes'] == plan['source_bytes'] and
         root_review['proof_status'] == 'SOURCE_ONLY_UNCOMPILED' and
         root_review['source_status'] == 'SOURCE_API_REVIEWED_UNCOMPILED' and root_review['compiled'] is False and
         root_review['actual_current'] is None and root_review['actual_object'] is None and
         type(root_review['compiler_calls']) is int and root_review['compiler_calls'] == 0 and
         root_review['full_kernel_acceptance'] is False,
         'Genuine current source/API adoption without a preexisting target object')

    need(type(contracts['additional_FULL_dependencies']) is list and
         len(contracts['additional_FULL_dependencies']) == 1,
         'Exactly one additional accepted FULL dependency')
    full_contract = contracts['additional_FULL_dependencies'][0]
    full_record = json.loads(read(package, full_contract['actual_review']))
    need(full_contract['module'] == ADDITIONAL_MODULE and
         full_contract['actual_review']['path'] == 'reference/generic16_Root_FULL.json' and
         full_contract['actual_review']['sha256'] == plan['generic16_Root_FULL_sha256'] and
         full_contract['accepted_commit'] == plan['generic16_Root_FULL_commit'],
         'Current exact generic16 FULL supplier')
    for key, expected in full_contract['required_fields'].items():
        need(key in full_record and typed_equal(full_record[key], expected),
             'Actual FULL typed selector: ' + key)
    need(full_record['schema'] == 'p196.root.rolling_pair_residue_memory0001.repair1.full_acceptance.v1' and
         full_record['status'] == 'FULL' and full_record['full_kernel_acceptance'] is True and
         full_record['module'] == ADDITIONAL_MODULE and
         type(full_record['accepted_dependencies']) is int and full_record['accepted_dependencies'] == 13 and
         type(full_record['total_closure']) is int and full_record['total_closure'] == 14,
         'Genuine strict compile, same-object kernel and fresh audit acceptance')
    full_source, full_object = full_record['source'], full_record['object']
    need(typed_equal(full_source, full_contract['source']) and
         typed_equal(full_object, full_contract['object']) and
         full_source['bytes'] == 6568 and
         full_source['sha256'] == 'ff17cf9a35a747ea92783f7e91b501c0de8fa8c19702c6136c925383219229b8' and
         full_source['git_blob'] == 'ac608402a3fbf06f4af1f890eb6ed555a9be5fcf' and
         full_object['bytes'] == 340616 and
         full_object['sha256'] == '4a9170762b39f27850515b1bbd84163f9aba11c4e37ce90fa3f140b495c5f3bc' and
         full_object['git_blob'] == 'de3c6cc88ade2ac22e0a2e6582df32c028914162',
         'Exact generic16 source and saved original object')
    need(typed_equal(full_record['actual'], full_contract['actual_tuple']) and
         full_record['actual']['source_commit'] == plan['generic16_actual_source_commit'] and
         full_record['actual']['run_id'] == plan['generic16_actual_run_id'] and
         full_record['actual']['job_id'] == plan['generic16_actual_job_id'] and
         full_record['actual']['run_attempt'] == 1 and full_record['actual']['event'] == 'push',
         'Actual accepted dependency tuple stays distinct from the future target tuple')
    for stage in ('compile', 'same_object_kernel', 'fresh_imported_axiom_audit'):
        need(type(full_record[stage]['returncode']) is int and full_record[stage]['returncode'] == 0,
             'Accepted original dependency stage: ' + stage)
    need(full_record['fresh_imported_axiom_audit']['endpoint_count'] == 5 and
         full_record['endpoints'] == full_contract['endpoints'] and
         len(full_record['endpoints']) == 5 and
         full_record['ordered_axioms'] == full_contract['ordered_axioms'] and
         all(type(value) is list and len(value) == len(set(value)) and set(value) <= ALLOWED_AXIOMS
             for value in full_record['ordered_axioms'].values()) and
         set(full_record['ordered_axioms']) == set(full_record['endpoints']) and
         full_record['original_scope'] == {'original_requests': 1, 'decoder_invocations': 1,
             'archive_requests': 0, 'permanently_closed': True} and
         full_record['prior_failed_original_and_decoder_permanently_closed'] is True and
         full_record['P196'] == 'UNRESOLVED',
         'Exact accepted dependency audit and permanently closed original scopes')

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
    need(source_inventory['schema'] == 'p196-rolling-pair-residue-memory32-0001-first-compile-import-inventory-v1' and
         source_inventory['accepted_import_module_count'] == 14 and
         source_inventory['target_closure_module_count'] == 15 and
         source_inventory['pending_import_module_count'] == 0 and
         source_inventory['source_sha256'] == plan['source_sha256'] and
         source_inventory['source_bytes'] == 9337, 'Exact accepted source inventory')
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
         [ADDITIONAL_MODULE],
         'Exact fourteen accepted imports and direct generic16 dependency')
    pins, accepted_files = {}, {}
    aliases = {row['module']: row for row in inventory['source_path_aliases']}
    need(len(aliases) == 0 and inventory['source_path_aliases'] == binding['source_path_aliases'] == [],
         'All fourteen accepted rows use their exact canonical runtime paths')
    for name, row in by_name.items():
        source_row = original_by_name[name]
        if name == ADDITIONAL_MODULE:
            need(source_row == full_contract['accepted_module_row'], 'Exact additional FULL source/object row')
        else:
            need(source_row == custody_by_name[name], 'Exact inherited accepted custody row')
        projected = dict(source_row)
        if name in aliases:
            alias = aliases[name]
            need(alias['source_from'] == source_row['source'] and alias['object_from'] == source_row['object'] and
                 alias['source_sha256'] == source_row['source_sha256'] and
                 alias['object_sha256'] == source_row['object_sha256'], 'Path alias preserves original bytes')
            projected['original_accepted_source_path'] = source_row['source']
            projected['original_accepted_object_path'] = source_row['object']
            projected['source'], projected['object'] = alias['source_to'], alias['object_to']
        need(row == projected, 'Accepted source/object row projection')
        if name != ADDITIONAL_MODULE:
            need(verification['source_modules_sha256'][name] == row['source_sha256'],
                 'Inherited original verification source')
        else:
            need(row['source_sha256'] == full_source['sha256'] and
                 row['source_bytes'] == full_source['bytes'] and
                 row['source_git_blob'] == full_source['git_blob'] and
                 row['object_sha256'] == full_object['sha256'] and
                 row['object_bytes'] == full_object['bytes'] and
                 row['object_git_blob'] == full_object['git_blob'],
                 'Additional exact genuine FULL source and object')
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
    need(requirements['required_paths'] == binding['protected_paths'] == plan['protected_paths'] == 38 and
         requirements['distinct_payloads'] == binding['distinct_payloads'] == len(contents) == 38 and
         len(destinations) == len({row['path'] for row in destinations}) == 38 and
         len(protected) == len({row['path'] for row in protected}) == 38 and
         requirements['accepted_dependencies'] == inputs['dependency_count'] == 14 and
         requirements['target_closure'] == inputs['complete_closure_count'] == 15 and
         inputs['status'] == 'FROZEN_ACCEPTED_IMPORTS_ONLY' and
         requirements['source_api_review_pending'] is inputs['source_api_review_pending'] is False,
         'Exact current protected inputs, fourteen imports and genuine reviews')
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
        ('accepted_dependencies/generic16_Root_FULL.json', 'reference/generic16_Root_FULL.json'),
        ('reviewed_input/RollingPairResidueMemory32_0001.lean.txt', 'compile_source/RollingPairResidueMemory32_0001.lean.txt')]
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
    return {'schema': 'p196-rolling-pair-residue-memory32-0001-first-compile-actual-dependency-readback-v1',
            'status': 'PASS_EXACT_ACCEPTED_CORE_AND_GENERIC16_FULL_IMPORT_BINDING',
            'accepted_dependency_modules': 14, 'complete_target_closure': 15,
            'protected_paths': 38, 'accepted_module_pins': pins,
            'source_api_review_sha256': plan['source_api_review_sha256'],
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0,
            'restoration_calls': 0, 'native_enablement': False}
