#!/usr/bin/env python3
"""Read only: bind the exact Numeric/Lookup union before SignedCapture restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'native_signed_capture_semantics/first_compile'
MODULE = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSignedCaptureSemantics'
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
         plan['accepted_dependencies'] == plan['required_dependencies'] == 90 and
         plan['pending_full_dependencies'] == 0 and plan['target_closure'] == 91,
         'All 90 exact imports require genuine acceptance before restoration')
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
    numeric_full = json.loads(read(package, contracts['numeric_full']))
    numeric_primary = json.loads(read(package, contracts['numeric_primary']))
    lookup_inventory = json.loads(read(package, contracts['lookup_source_inventory']))
    lookup_root = json.loads(read(package, contracts['lookup_strict_root']))
    lookup_receipt = json.loads(read(package, contracts['lookup_strict_receipt']))
    lookup_report = json.loads(read(package, contracts['lookup_strict_report']))
    known_pairs = json.loads(read(package, contracts['known_pair_inventory']))
    gate = pinned_json(package, 'lookup_full_gate.json', plan['lookup_full_gate_sha256'])
    need(binding['schema'] == 'p196-native-signed-capture-semantics-accepted-import-binding-v1' and
         binding['status'] == 'FROZEN_EXACT_NUMERIC_AND_LOOKUP_FULL_IMPORTS' and
         binding['source_commit'] == plan['compile_preparation_commit'] ==
         'ee270bd6beb72b5d0f2fea0bba8085a7bb723b9f' and
         binding['module'] == MODULE and binding['source_sha256'] == plan['source_sha256'] ==
         'a8ef2b36534cb3f9dcccf454d4a49dc51536fd586d26ef116c3ba4a11b3855f4' and
         binding['source_bytes'] == plan['source_bytes'] == 13047 and
         binding['lookup_full_gate_sha256'] == plan['lookup_full_gate_sha256'] and
         binding['lookup_full_acceptance_pending'] is False,
         'Exact unchanged SignedCapture source and separately bound Lookup FULL')
    need(root_source == source_review and
         source_review['schema'] == 'p196-root-native-signed-capture-semantics-source-api-v1' and
         source_review['status'] == 'PASS_NATIVE_SIGNED_CAPTURE_SEMANTICS_SOURCE_API' and
         source_review['reviewed_commit'] == plan['compile_preparation_commit'] and
         source_review['source_sha256'] == plan['source_sha256'] and source_review['source_bytes'] == 13047 and
         source_review['accepted_import_module_count'] == 89 and
         source_review['pending_import_module_count'] == 1 and
         source_review['all_import_module_count'] == 90 and source_review['complete_target_closure'] == 91 and
         source_review['module_count'] == 1 and source_review['endpoint_count'] == 3 and
         source_review['ordered_endpoints'] == plan['endpoints'] and
         source_review['root_source_checks_pass'] is True and source_review['source_only'] is True,
         'Historical source/API 89-plus-one scope is preserved without retroactive edits')
    need(source_inventory['schema'] == 'p196-native-signed-capture-semantics-import-inventory-v1' and
         source_inventory['status'] == 'SOURCE_ONLY_ONE_PENDING_LOOKUP_IMPORT' and
         source_inventory['accepted_import_module_count'] == 89 and
         source_inventory['pending_import_module_count'] == 1 and
         source_inventory['all_import_module_count'] == 90 and
         source_inventory['target_closure_module_count'] == 91 and
         source_inventory['source']['sha256'] == plan['source_sha256'] and
         source_inventory['source']['bytes'] == 13047 and len(source_inventory['pending_modules']) == 1,
         'Exact historical source inventory remains historical')
    need(binding['accepted_dependencies'] == binding['required_dependencies'] == 90 and
         binding['pending_full_dependencies'] == 0 and binding['target_closure'] == 91 and
         binding['protected_paths'] == plan['protected_paths'] and
         binding['distinct_payloads'] == plan['distinct_payloads'] and
         all(type(binding[key]) is int and binding[key] == 0 for key in
             ('old_import_compiles', 'old_proof_replays', 'compiler_calls', 'checker_calls', 'restoration_calls')) and
         contracts['schema'] == 'p196-native-signed-capture-semantics-acceptance-contracts-v1' and
         contracts['status'] == 'BOUND_EXACT_NUMERIC_AND_LOOKUP_FULL_EVIDENCE',
         'Exact current acceptance contract and zero inherited proof calls')
    numeric_module = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause'
    lookup_module = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture'
    need(source_inventory['pending_modules'][0]['module'] == lookup_module and
         source_inventory['pending_modules'][0]['source_sha256'] ==
         '2ac1897d7200a2a21c3df329ac954d16124247b04854e12131962beef511adfb' and
         source_inventory['pending_modules'][0]['source_bytes'] == 22119,
         'Only the exact repaired Lookup dependency was pending')
    need(numeric_full['schema'] == 'p196-root-original-full-acceptance-v1' and
         numeric_full['status'] == 'PASS_PROFILE_COMPACT_NUMERIC_CLAUSE_ORIGINAL_FULL_ACCEPTANCE' and
         numeric_full['all_checks_pass'] is True and
         numeric_full['accepted_dependency_modules'] == 85 and numeric_full['logical_module_count'] == 86 and
         numeric_full['primary_sha256'] == contracts['numeric_primary']['sha256'] and
         numeric_primary['accepted_dependency_modules'] == 85 and numeric_primary['logical_module_count'] == 86 and
         numeric_primary['incomplete_modules'] == [] and numeric_primary['module_count'] == 1 and
         numeric_primary['fresh_kernel_replays'] == 1 and numeric_primary['fresh_endpoint_audits'] == 6 and
         numeric_primary['accepted_dependency_compiles'] == numeric_primary['accepted_dependency_replays'] == 0 and
         numeric_primary['source_recompiles_during_official_gate'] == 0 and
         type(numeric_primary['modules']) is list and len(numeric_primary['modules']) == 1 and
         numeric_full['module'] == numeric_primary['modules'][0],
         'Genuine accepted Numeric 85-plus-one closure and original FULL bytes')
    numeric_row = numeric_primary['modules'][0]
    need(numeric_row['module'] == numeric_module and
         numeric_row['source_sha256'] == '396c21e61a45a61dd83653d2dac86168980e19267f67b09e250a467e86b42848' and
         numeric_row['source_bytes'] == 12883 and
         numeric_row['object_sha256'] == 'bd8bd67c01460d02da556ec74a62217d0aa3c2eb12c2f52b75d347c13bd3ed77' and
         numeric_row['object_bytes'] == 391976,
         'The exact accepted existing integer literal/clause semantics object')
    numeric_pairs = dict(numeric_primary['accepted_module_pins'])
    need(len(numeric_pairs) == 85 and numeric_module not in numeric_pairs, 'Exact 85 Numeric parents')
    numeric_pairs[numeric_module] = {'source': numeric_row['source_sha256'], 'object': numeric_row['object_sha256']}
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
    need(gate['schema'] == 'p196-native-signed-capture-lookup-full-activation-gate-v1' and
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
    need(len(historical) == 89 and len(source_inventory['modules']) == 89 and
         len(set(numeric_pairs) & set(lookup_pairs)) == 28,
         'Exact accepted union cardinality without duplicate recompilation')
    union = dict(numeric_pairs)
    for name, pair in lookup_pairs.items():
        need(name not in union or union[name] == pair, 'All 28 common accepted pairs agree')
        union[name] = pair
    need(len(union) == 89 and
         union == {name: {'source': row['source_sha256'], 'object': row['object_sha256']}
                   for name, row in historical.items()},
         'The original 89 FULL parents are unchanged')
    union[lookup_module] = expected_lookup_closure[lookup_module]
    need(len(union) == 90, 'One later accepted Lookup object makes exactly 90 imports')
    need(inventory['schema'] == 'p196-native-signed-capture-semantics-runtime-import-inventory-v1' and
         inventory['status'] == 'ALL_90_IMPORTS_FULL_ACCEPTED_NEW_TARGET_UNCOMPILED' and
         inventory['module'] == MODULE and inventory['source_sha256'] == plan['source_sha256'] and
         inventory['source_bytes'] == 13047 and inventory['accepted_dependency_modules'] == 90 and
         inventory['required_dependency_modules'] == 90 and inventory['pending_full_dependency_modules'] == 0 and
         inventory['prospective_total_module_closure'] == 91 and
         inventory['direct_p196_imports'] == [lookup_module, numeric_module],
         'Exact runtime 90-import inventory with the two actual direct imports')
    rows = inventory['modules']
    by_name = {row['module']: row for row in rows}
    known_by_name = {row['module']: row for row in known_pairs['modules']}
    need(len(rows) == len(by_name) == len(known_by_name) == 90 and set(by_name) == set(union) and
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
    need(len(expected_files) == 180, 'All 90 complete source/object pairs are protected')
    import_expected = [{'path': path, **pin} for path, pin in sorted(expected_files.items())]
    need(import_receipt['schema'] == 'p196-native-signed-capture-semantics-accepted-imports-v1' and
         import_receipt['status'] == 'FROZEN_REQUIRED_SOURCE_OBJECT_IMPORTS_LOOKUP_FULL_GATE_REQUIRED' and
         import_receipt['accepted_dependency_modules'] == import_receipt['required_dependency_modules'] == 90 and
         import_receipt['pending_full_dependency_modules'] == 0 and import_receipt['target_closure_modules'] == 91 and
         import_receipt['protected_files'] == import_expected,
         'Exact 180 imported source/object protection descriptors')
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
    need(len(expected_files) == plan['protected_paths'] == 201,
         'All required import, tool and evidence inputs are protected')
    need(inputs['schema'] == 'p196-native-signed-capture-semantics-execution-inputs-v1' and
         inputs['status'] == 'FROZEN_REQUIRED_IMPORT_BYTES_LOOKUP_FULL_GATE_REQUIRED' and
         inputs['module'] == MODULE and inputs['source_sha256'] == plan['source_sha256'] and
         inputs['dependency_count'] == 90 and inputs['complete_closure_count'] == 91 and
         inputs['protected_files'] == [{'path': path, **pin} for path, pin in sorted(expected_files.items())],
         'Complete canonical compile protection map')
    need(requirements['schema'] == 'p196-native-signed-capture-semantics-restoration-requirements-v1' and
         requirements['status'] == 'BOUND_EXACT_ACCEPTED_IMPORTS' and
         requirements['workspace_root'] == str(ROOT) and
         requirements['required_paths'] == len(expected_files) and
         requirements['accepted_dependencies'] == requirements['required_dependencies'] == 90 and
         requirements['pending_full_dependencies'] == 0 and requirements['target_closure'] == 91 and
         requirements['source_api_review_pending'] is False and requirements['lookup_full_acceptance_pending'] is False,
         'Exact current requirements and acceptance state')
    destinations = requirements['destinations']
    contents = requirements['contents']
    need(type(destinations) is list and len(destinations) == len(expected_files) and
         len({row['path'] for row in destinations}) == len(expected_files) and
         type(contents) is dict and len(contents) == plan['distinct_payloads'] == 200,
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
         sorted(row['artifact_id'] for row in requirements['artifacts']) == [17786433755, 17789011542, 17794383142],
         'The three original immutable runtime/common/factoring artifact descriptors are unchanged')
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
    return {'schema': 'p196-native-signed-capture-semantics-actual-dependency-readback-v1',
            'status': 'PASS_EXACT_ACCEPTED_NUMERIC_AND_LOOKUP_FULL_IMPORT_BINDING',
            'accepted_dependency_modules': 90, 'complete_target_closure': 91,
            'protected_paths': len(expected_files), 'distinct_payloads': len(contents),
            'accepted_module_pins': union, 'old_import_compiles': 0, 'old_proof_replays': 0,
            'lookup_full_acceptance_pending': False, 'compiler_calls': 0, 'checker_calls': 0,
            'restoration_calls': 0, 'native_enablement': False,
            'source_api_review_sha256': plan['source_api_review_sha256']}

