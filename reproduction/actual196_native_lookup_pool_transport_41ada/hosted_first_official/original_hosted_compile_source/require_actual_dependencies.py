#!/usr/bin/env python3
"""Read only: bind the exact Lookup closure before PoolTransport restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'native_lookup_pool_transport/first_compile'
MODULE = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupPoolTransport'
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
         plan['lookup_full_acceptance_pending'] is False and
         plan['accepted_dependencies'] == plan['required_dependencies'] == 32 and
         plan['pending_full_dependencies'] == 0 and plan['target_closure'] == 33,
         'All 32 exact imports require genuine acceptance before restoration')
    binding = pinned_json(package, 'dependency_binding.json', plan['dependency_binding_sha256'])
    contracts = pinned_json(package, 'acceptance_contracts.json', plan['acceptance_contracts_sha256'])
    inventory = pinned_json(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    inputs = pinned_json(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    requirements = pinned_json(package, 'requirements.json', plan['requirements_sha256'])
    import_receipt = pinned_json(package, 'accepted_imports.json', plan['accepted_import_receipt_sha256'])
    source_review = pinned_json(package, 'compile_source/independent_source_API_review.json',
                                plan['source_api_review_sha256'])
    source_inventory = json.loads(read(package, contracts['source_inventory']))
    root_source = json.loads(read(package, contracts['root_source_adoption']))
    root_binding = json.loads(read(package, contracts['root_actual_dependency_binding']))
    root_inventory = json.loads(read(package, contracts['root_actual_import_inventory']))
    prepared_imports = json.loads(read(package, contracts['prepared_import_restore_inputs']))
    lookup_inventory = json.loads(read(package, contracts['lookup_source_inventory']))
    lookup_root = json.loads(read(package, contracts['lookup_strict_root']))
    lookup_receipt = json.loads(read(package, contracts['lookup_strict_receipt']))
    lookup_report = json.loads(read(package, contracts['lookup_strict_report']))
    known_pairs = json.loads(read(package, contracts['known_pair_inventory']))
    gate = pinned_json(package, 'lookup_full_gate.json', plan['lookup_full_gate_sha256'])
    need(binding['schema'] == 'p196-native-lookup-pool-transport-accepted-import-binding-v1' and
         binding['status'] == 'FROZEN_EXACT_LOOKUP_FULL_IMPORTS' and
         binding['source_commit'] == plan['compile_preparation_commit'] ==
         '36404855fb6019f438227b3ae4d83c3adac3a13d' and
         binding['module'] == MODULE and binding['source_sha256'] == plan['source_sha256'] ==
         'bbc2646384a63fa6433809b657691551a3b56ae4129c95e294178b0d5dc59959' and
         binding['source_bytes'] == plan['source_bytes'] == 6763 and
         binding['lookup_full_gate_sha256'] == plan['lookup_full_gate_sha256'] and
         binding['lookup_full_acceptance_pending'] is False,
         'Exact unchanged PoolTransport source and separately bound Lookup FULL')
    need(root_source == source_review and
         source_review['schema'] == 'p196-root-native-lookup-pool-transport-source-api-v1' and
         source_review['status'] == 'PASS_NATIVE_LOOKUP_POOL_TRANSPORT_SOURCE_API' and
         source_review['reviewed_commit'] == plan['compile_preparation_commit'] and
         source_review['source_sha256'] == plan['source_sha256'] and source_review['source_bytes'] == 6763 and
         source_review['accepted_import_module_count'] == 31 and
         source_review['pending_import_module_count'] == 1 and
         source_review['all_import_module_count'] == 32 and source_review['target_closure_module_count'] == 33 and
         source_review['endpoint_count'] == 4 and source_review['endpoints'] == plan['endpoints'] and
         source_review['final_source_API_acceptance'] is True and
         source_review['root_new_binding_checks_pass'] is True and source_review['source_only'] is True,
         'Historical source/API 31-plus-one scope is preserved without retroactive edits')
    need(source_inventory['schema'] == 'p196-native-lookup-pool-transport-import-inventory-v1' and
         source_inventory['status'] == '31_ACCEPTED_IMPORTS_PLUS_LOOKUP_FULL_PENDING_NEW_TARGET_UNCOMPILED' and
         source_inventory['accepted_import_module_count'] == 31 and
         source_inventory['pending_import_module_count'] == 1 and
         source_inventory['all_import_module_count'] == 32 and
         source_inventory['target_closure_module_count'] == 33 and
         source_inventory['source']['sha256'] == plan['source_sha256'] and
         source_inventory['source']['bytes'] == 6763 and len(source_inventory['pending_modules']) == 1 and
         source_inventory['pending_modules'][0]['object_sha256'] is None and
         source_inventory['pending_modules'][0]['object_bytes'] is None,
         'Exact historical source inventory remains historical')
    need(binding['accepted_dependencies'] == binding['required_dependencies'] == 32 and
         binding['pending_full_dependencies'] == 0 and binding['target_closure'] == 33 and
         binding['protected_paths'] == plan['protected_paths'] and
         binding['distinct_payloads'] == plan['distinct_payloads'] and
         all(type(binding[key]) is int and binding[key] == 0 for key in
             ('old_import_compiles', 'old_proof_replays', 'compiler_calls', 'checker_calls', 'restoration_calls')) and
         contracts['schema'] == 'p196-native-lookup-pool-transport-acceptance-contracts-v1' and
         contracts['status'] == 'BOUND_EXACT_LOOKUP_FULL_EVIDENCE',
         'Exact current acceptance contract and zero inherited proof calls')
    # This target imports the accepted Lookup closure only.
    lookup_module = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture'
    need(source_inventory['pending_modules'][0]['module'] == lookup_module and
         source_inventory['pending_modules'][0]['source_sha256'] ==
         '2ac1897d7200a2a21c3df329ac954d16124247b04854e12131962beef511adfb' and
         source_inventory['pending_modules'][0]['source_bytes'] == 22119,
         'Only the exact repaired Lookup dependency was pending')
    need(root_binding['schema'] == 'p196-native-lookup-pool-transport-actual-parent-FULL-binding-v1' and
         root_binding['status'] == 'ACTUAL_LOOKUP_FULL_BOUND_TARGET_SOURCE_API_RETAINED' and
         root_binding['source_preparation'] == plan['compile_preparation_commit'] and
         root_binding['source']['sha'] == plan['source_sha256'] and root_binding['source']['bytes'] == 6763 and
         root_binding['source_API_commit'] == 'ae1d5d1b2fc654cd2ea2868d3075322c14909d4e' and
         root_binding['source_API']['sha'] == plan['source_api_review_sha256'] and
         root_binding['lookup_FULL_commit'] == binding['lookup_full_acceptance_commit'] and
         root_binding['lookup_FULL']['sha'] == gate['actual']['root_full_acceptance']['sha256'] and
         root_binding['lookup_original_official_report']['sha'] == gate['actual']['official_report']['sha256'] and
         root_binding['accepted_imports'] == 32 and root_binding['target_closure'] == 33 and
         root_binding['endpoint_count'] == 4 and root_binding['endpoints'] == plan['endpoints'] and
         root_binding['source_changed'] is False and root_binding['target_full_acceptance'] is False and
         root_binding['new_checks_pass'] is True and root_binding['all32_imports_match_actual_parent_complete_closure'] is True,
         'Genuine Root actual Lookup FULL binding preserves the unchanged target and four endpoint names')
    need(root_inventory['schema'] == 'p196-native-lookup-pool-transport-full-bound-import-inventory-v1' and
         root_inventory['status'] == 'ALL_32_IMPORTS_FULL_BOUND_TARGET_UNCOMPILED' and
         root_inventory['accepted_import_module_count'] == root_inventory['all_import_module_count'] == 32 and
         root_inventory['pending_import_module_count'] == 0 and
         root_inventory['target_closure_module_count'] == 33 and root_inventory['pending_modules'] == [] and
         len(root_inventory['modules']) == 32 and
         root_inventory['modules'][:31] == source_inventory['modules'] and
         root_inventory['modules'][31]['module'] == lookup_module and
         root_inventory['source'] == source_inventory['source'] and root_inventory['target_compiled'] is False,
         'All 31 original rows and the sole actual accepted Lookup row are retained exactly')
    need(prepared_imports['schema'] == 'p196-native-lookup-pool-transport-prepared-accepted-import-restoration-v1' and
         prepared_imports['status'] == 'PREPARED_EXACT_32_ACCEPTED_IMPORT_PAIRS_TARGET_UNCOMPILED' and
         prepared_imports['target_source']['sha'] == plan['source_sha256'] and
         prepared_imports['target_source']['bytes'] == 6763 and
         prepared_imports['dependency_binding_commit'] == 'bfe6da7e38a3c09318fcedef609ffe9241651971' and
         prepared_imports['accepted_modules'] == 32 and prepared_imports['target_closure'] == 33 and
         prepared_imports['required_paths'] == prepared_imports['distinct_payloads'] == 64 and
         len(prepared_imports['destinations']) == len(prepared_imports['contents']) == 64 and
         prepared_imports['original_destination_and_locator_bytes_unchanged'] is True and
         prepared_imports['object_reconstruction'] == prepared_imports['preparation_original_reads'] == 0 and
         prepared_imports['dependency_only'] is True,
         'Root prepared import-only transport is explicit and is not the complete operations boundary')
    need(lookup_inventory['schema'] == 'p196-native-lookup-clause-capture-elaboration-repair1-import-inventory-v1' and
         lookup_inventory['accepted_import_module_count'] == lookup_inventory['all_import_module_count'] == 31 and
         lookup_inventory['pending_import_module_count'] == 0 and
         lookup_inventory['target_closure_module_count'] == 32 and
         len(lookup_inventory['modules']) == 31 and lookup_inventory['pending_modules'] == [],
         'Exact historical 31 accepted Lookup parent pairs')
    lookup_rows = {row['module']: row for row in lookup_inventory['modules']}
    need(len(lookup_rows) == 31 and lookup_module not in lookup_rows, 'Unique Lookup parents only')
    lookup_pairs = {name: {'source': row['source_sha256'], 'object': row['object_sha256']}
                    for name, row in lookup_rows.items()}
    need(lookup_root['schema'] == 'p196-root-native-lookup-repair1-strict-compile-adoption-v1' and
         lookup_root['status'] == 'ACCEPTED_STRICT_COMPILE_ONLY_OFFICIAL_PENDING' and
         lookup_root['strict_compilation_adopted'] is True and
         lookup_root['accepted_imports'] == 31 and lookup_root['total_closure'] == 32 and
         lookup_root['restored_inputs'] == 81 and lookup_root['protected_inputs'] == 82 and
         lookup_root['original_intake_closed'] is True and
         lookup_root['official_replays'] == 0 and lookup_root['full_kernel_acceptance'] is False,
         'Original strict acceptance is not relabeled as FULL')
    known_lookup = gate['known_strict']
    for key in ('module', 'source_sha256', 'source_bytes', 'object_sha256', 'object_bytes',
                'compile_receipt_sha256'):
        need(lookup_root[key] == known_lookup[key], 'Genuine Lookup strict identity: ' + key)
    need(lookup_receipt['status'] == 'COMPILER_SUCCESS' and lookup_receipt['returncode'] == 0 and
         lookup_receipt['source_sha256'] == known_lookup['source_sha256'] and
         lookup_receipt['object_sha256'] == known_lookup['object_sha256'] and
         lookup_receipt['object_bytes'] == known_lookup['object_bytes'] and
         lookup_receipt['protected_inputs_before'] == lookup_receipt['protected_inputs_after'] and
         len(lookup_receipt['protected_inputs_before']) == 82 and lookup_receipt['protected_inputs_unchanged'] is True,
         'Original strict successful receipt and protected boundary')
    need(lookup_report['schema'] == 'p196-native-lookup-clause-capture-hosted-compiled-only-v1' and
         lookup_report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and
         lookup_report['accepted_dependencies'] == 31 and
         lookup_report['original_protected_paths'] == 81 and lookup_report['actual_compile_protection_entries'] == 82 and
         lookup_report['old_inputs_unchanged'] is True and lookup_report['official_replays'] == 0 and
         lookup_report['full_kernel_acceptance'] is False and
         lookup_report['compile_receipt_sha256'] == known_lookup['compile_receipt_sha256'],
         'Original same-object compiled report remains strict-only')
    expected_lookup_closure = dict(lookup_pairs)
    expected_lookup_closure[lookup_module] = {'source': known_lookup['source_sha256'],
                                             'object': known_lookup['object_sha256']}
    need(lookup_report['complete_closure'] == expected_lookup_closure,
         'Every actual Lookup compile import and its new object agrees')
    need(gate['schema'] == 'p196-native-lookup-pool-transport-lookup-full-activation-gate-v1' and
         gate['status'] == 'BOUND_GENUINE_LOOKUP_FULL_ACCEPTANCE' and
         gate['full_acceptance_pending'] is False and
         gate['actual_full_acceptance_commit'] == binding['lookup_full_acceptance_commit'],
         'Later genuine Lookup FULL evidence must be explicitly bound')
    full_root = json.loads(read(package, gate['actual']['root_full_acceptance']))
    full_expected = {
        'module': lookup_module, 'source_sha256': known_lookup['source_sha256'],
        'object_sha256': known_lookup['object_sha256'], 'object_bytes': known_lookup['object_bytes'],
        'compile_receipt_sha256': known_lookup['compile_receipt_sha256'],
        'primary_sha256': gate['actual']['primary']['sha256'],
        'official_receipt_sha256': gate['actual']['official_receipt']['sha256'],
        'invocation_receipt_sha256': gate['actual']['invocation_receipt']['sha256'],
        'official_report_sha256': gate['actual']['official_report']['sha256'],
        'full_kernel_acceptance': True, 'official_replay_count': 1,
        'endpoints': gate['required_full_scope']['endpoints'],
    }
    need(type(gate['actual_root_fields']) is dict and set(gate['actual_root_fields']) == set(full_expected),
         'Complete actual FULL acceptance selector contract')
    for key, expected in full_expected.items():
        selector = gate['actual_root_fields'][key]
        need(type(selector) is list and 1 <= len(selector) <= 8, 'Bounded actual FULL selector')
        observed = full_root
        for part in selector:
            need(type(part) is str and 1 <= len(part) <= 128 and type(observed) is dict and part in observed,
                 'Actual FULL selector exists')
            observed = observed[part]
        need(type(observed) is type(expected) and observed == expected, 'Actual Lookup FULL field: ' + key)
    historical = {row['module']: row for row in source_inventory['modules']}
    need(len(historical) == len(source_inventory['modules']) == 31 and
         lookup_pairs == {name: {'source': row['source_sha256'], 'object': row['object_sha256']}
                          for name, row in historical.items()},
         'The original 31 FULL source/object pairs equal the accepted Lookup parent closure')
    union = expected_lookup_closure
    need(len(union) == 32 and
         union == {row['module']: {'source': row['source_sha256'], 'object': row['object_sha256']}
                   for row in root_inventory['modules']},
         'The actual Lookup FULL object produces exactly 32 accepted imports')
    need(inventory['schema'] == 'p196-native-lookup-pool-transport-runtime-import-inventory-v1' and
         inventory['status'] == 'ALL_32_IMPORTS_FULL_ACCEPTED_NEW_TARGET_UNCOMPILED' and
         inventory['module'] == MODULE and inventory['source_sha256'] == plan['source_sha256'] and
         inventory['source_bytes'] == 6763 and inventory['accepted_dependency_modules'] == 32 and
         inventory['required_dependency_modules'] == 32 and inventory['pending_full_dependency_modules'] == 0 and
         inventory['prospective_total_module_closure'] == 33 and
         inventory['direct_p196_imports'] == [lookup_module],
         'Exact runtime 32-import inventory with its one actual direct import')
    rows = inventory['modules']
    by_name = {row['module']: row for row in rows}
    known_by_name = {row['module']: row for row in known_pairs['modules']}
    need(len(rows) == len(by_name) == len(known_by_name) == 32 and set(by_name) == set(union) and
         binding['accepted_module_pins'] == union, 'Complete exact runtime import union')
    expected_files = {}
    for name, row in by_name.items():
        known = known_by_name[name]
        for kind, suffix in (('source', '.lean'), ('object', '.olean')):
            canonical_path = 'anchored_successor_normalization/native/lean/' + name.replace('.', '/') + suffix
            need(row[kind] == canonical_path and row[kind + '_sha256'] == known[kind + '_sha256'] ==
                 union[name][kind] and type(row[kind + '_bytes']) is int and
                 row[kind + '_bytes'] == known[kind + '_bytes'] and row[kind + '_bytes'] > 0,
                 'Exact canonical source/object bytes: ' + name + '/' + kind)
            path = str(ROOT / canonical_path)
            need(path not in expected_files, 'Unique canonical source/object path')
            expected_files[path] = {'sha256': row[kind + '_sha256'], 'bytes': row[kind + '_bytes']}
        need(row['direct_p196_imports'] == known['direct_p196_imports'] and
             set(row['direct_p196_imports']) <= set(by_name), 'Exact accepted import graph')
    need(len(expected_files) == 64, 'All 32 complete source/object pairs are protected')
    prepared_by_path = {row['path']: row for row in prepared_imports['destinations']}
    need(len(prepared_by_path) == 64 and
         {path: {'sha256': row['sha256'], 'bytes': row['bytes']}
          for path, row in prepared_by_path.items()} == expected_files,
         'Every prepared original physical import path exactly matches the canonical 32-pair boundary')
    requirements_by_path = {row['path']: row for row in requirements['destinations']}
    for path, row in prepared_by_path.items():
        need(requirements_by_path.get(path) == row and
             requirements['contents'][row['content_key']] == prepared_imports['contents'][row['content_key']],
             'Unchanged physical import destination and complete original locator: ' + path)
    import_expected = [{'path': path, **pin} for path, pin in sorted(expected_files.items())]
    need(import_receipt['schema'] == 'p196-native-lookup-pool-transport-accepted-imports-v1' and
         import_receipt['status'] == 'FROZEN_REQUIRED_SOURCE_OBJECT_IMPORTS_LOOKUP_FULL_GATE_REQUIRED' and
         import_receipt['accepted_dependency_modules'] == import_receipt['required_dependency_modules'] == 32 and
         import_receipt['pending_full_dependency_modules'] == 0 and import_receipt['target_closure_modules'] == 33 and
         import_receipt['protected_files'] == import_expected,
         'Exact 64 imported source/object protection descriptors')
    expected_files[str(ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean')] = {
        'sha256': COMPILER, 'bytes': 8880}
    expected_files[str(ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker')] = {
        'sha256': CHECKER, 'bytes': 154840392}
    need(type(contracts['evidence_aliases']) is list, 'Explicit frozen evidence aliases')
    for row in contracts['evidence_aliases']:
        need(type(row) is dict and set(row) == {'package_path', 'workspace_relative', 'sha256', 'bytes'},
             'Exact evidence alias descriptor shape')
        raw = read(package, {'path': row['package_path'], 'sha256': row['sha256'], 'bytes': row['bytes']})
        name = str(ROOT / relative(row['workspace_relative']))
        need(name.startswith(str(D) + '/') and name not in expected_files, 'Owned unique evidence destination')
        expected_files[name] = {'sha256': digest(raw), 'bytes': len(raw)}
    need(len(expected_files) == plan['protected_paths'] == 86,
         'All required import, tool and evidence inputs are protected')
    need(inputs['schema'] == 'p196-native-lookup-pool-transport-execution-inputs-v1' and
         inputs['status'] == 'FROZEN_REQUIRED_IMPORT_BYTES_LOOKUP_FULL_GATE_REQUIRED' and
         inputs['module'] == MODULE and inputs['source_sha256'] == plan['source_sha256'] and
         inputs['dependency_count'] == 32 and inputs['complete_closure_count'] == 33 and
         inputs['protected_files'] == [{'path': path, **pin} for path, pin in sorted(expected_files.items())],
         'Complete canonical compile protection map')
    need(requirements['schema'] == 'p196-native-lookup-pool-transport-restoration-requirements-v1' and
         requirements['status'] == 'BOUND_EXACT_ACCEPTED_IMPORTS' and
         requirements['workspace_root'] == str(ROOT) and
         requirements['required_paths'] == len(expected_files) and
         requirements['accepted_dependencies'] == requirements['required_dependencies'] == 32 and
         requirements['pending_full_dependencies'] == 0 and requirements['target_closure'] == 33 and
         requirements['source_api_review_pending'] is False and requirements['lookup_full_acceptance_pending'] is False,
         'Exact current requirements and acceptance state')
    destinations = requirements['destinations']
    contents = requirements['contents']
    need(type(destinations) is list and len(destinations) == len(expected_files) and
         len({row['path'] for row in destinations}) == len(expected_files) and
         type(contents) is dict and len(contents) == plan['distinct_payloads'] == 85,
         'Exact destination and distinct content counts')
    for row in destinations:
        need(set(row) == {'path', 'sha256', 'bytes', 'content_key'} and
             row['path'] in expected_files and
             {'sha256': row['sha256'], 'bytes': row['bytes']} == expected_files[row['path']] and
             row['content_key'] == row['sha256'] and row['content_key'] in contents,
             'Every restored destination has the original exact descriptor')
        content = contents[row['content_key']]
        need(content['sha256'] == row['sha256'] and content['bytes'] == row['bytes'] and
             content['kind'] in {'git_blob', 'artifact_member', 'runtime_manifest_field', 'gzip_decode'},
             'Only retained bounded source/object transport kinds')
    need(set(contents) == {row['content_key'] for row in destinations},
         'No unused or undeclared payloads are restored')
    runtime = json.loads(read(package, contracts['runtime_descriptors']))
    need(requirements['artifacts'] == runtime['artifacts'] and requirements['runtime'] == runtime['runtime'] and
         sorted(row['artifact_id'] for row in requirements['artifacts']) == [17786433755, 17789011542],
         'The two selected original immutable runtime/common artifact descriptors are unchanged')
    index = pinned_json(package, 'checkout_payload_index.json', plan['checkout_payload_index_sha256'])
    expected_checkout = {}
    for content in contents.values():
        candidate = content if content['kind'] == 'git_blob' else content.get('carrier')
        if candidate is None:
            continue
        need(candidate['kind'] == 'git_blob' and
             candidate['repository'] == 'taco-jpg/p196-algorithm' and
             re.fullmatch('[0-9a-f]{40}', candidate['blob']) is not None,
             'Only exact immutable same-repository checkout payloads or carriers')
        pin = {'git_blob': candidate['blob'], 'sha256': candidate['sha256'], 'bytes': candidate['bytes']}
        need(pin['sha256'] not in expected_checkout or expected_checkout[pin['sha256']] == pin,
             'Duplicate payloads have one exact immutable identity')
        expected_checkout[pin['sha256']] = pin
    need({row['sha256']: {key: row[key] for key in ('git_blob', 'sha256', 'bytes')}
          for row in index['entries']} == expected_checkout and
         len(index['entries']) == len(expected_checkout) == plan['checkout_payload_count'] and
         index['git_tree'] == plan['checkout_payload_tree'] and
         index['origin_requirements']['sha256'] == plan['requirements_sha256'],
         'Every direct and gzip-carrier Git payload is supplied by the exact reviewed checkout tree')
    return {'schema': 'p196-native-lookup-pool-transport-actual-dependency-readback-v1',
            'status': 'PASS_EXACT_ACCEPTED_LOOKUP_FULL_IMPORT_BINDING',
            'accepted_dependency_modules': 32, 'complete_target_closure': 33,
            'protected_paths': len(expected_files), 'distinct_payloads': len(contents),
            'accepted_module_pins': union, 'old_import_compiles': 0, 'old_proof_replays': 0,
            'lookup_full_acceptance_pending': False, 'compiler_calls': 0, 'checker_calls': 0,
            'restoration_calls': 0, 'native_enablement': False,
            'source_api_review_sha256': plan['source_api_review_sha256']}

