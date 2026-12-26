#!/usr/bin/env python3
"""Read only: bind the accepted base and actual Prefix FULL dependency before Lookup restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'native_lookup_clause_capture/first_compile'
MODULE = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture'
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
    source_review = pinned_json(package, 'compile_source/independent_repair_source_API_review.json',
                                plan['source_api_review_sha256'])
    original_source_review = pinned_json(package, 'compile_source/independent_source_API_review.json',
                                         plan['original_source_api_review_sha256'])
    source_inventory = json.loads(read(package, contracts['source_inventory']))
    repaired_inventory = json.loads(read(package, contracts['repaired_source_inventory']))
    custody_inventory = json.loads(read(package, contracts['custody_inventory']))
    need(plan['prefix_full_acceptance_pending'] is False and
         binding['prefix_full_gate_sha256'] == plan['prefix_full_gate_sha256'],
         'The reviewed coordinator must bind genuine Prefix FULL before any restoration')
    root_source = json.loads(read(package, contracts['root_source_adoption']))
    need(root_source == original_source_review and
         root_source['status'] == 'PASS_NATIVE_LOOKUP_CLAUSE_CAPTURE_SOURCE_API' and
         root_source['reviewed_commit'] == 'bc42847aee47e6d325a6322010c9792687a0a491' and
         root_source['source_sha256'] == '2a979c57d94c2463bb9991a340207e2ad6ce2e4b30016b59396ca74a81fdd6a5' and root_source['source_bytes'] == 22032 and
         root_source['accepted_import_module_count'] == 31 and root_source['pending_import_module_count'] == 0 and
         root_source['target_closure_module_count'] == 32,
         'The original Root source/API review is retained unchanged under both historical evidence aliases')
    original = contracts['accepted_native_cnf']
    verification = json.loads(read(package, original['verification']))
    summary = json.loads(read(package, original['canonical_summary']))
    need(binding['schema'] == 'p196-native-lookup-clause-capture-accepted-import-binding-v1' and
         binding['status'] == 'FROZEN_BASE_AND_KNOWN_PREFIX_BYTES_FULL_GATE_REQUIRED' and
         binding['source_api_review_pending'] is False and
         binding['source_commit'] == plan['compile_preparation_commit'] ==
         contracts['source_api']['required_subject_commit'] and
         binding['module'] == MODULE and binding['source_sha256'] == plan['source_sha256'] and
         binding['source_bytes'] == plan['source_bytes'] == 22119,
         'Exact new source and accepted-dependency binding')
    need(contracts['schema'] == 'p196-native-lookup-clause-capture-acceptance-contracts-v1' and
         contracts['source_api']['required_status'] == source_review['status'] ==
         'PASS_NATIVE_LOOKUP_CLAUSE_CAPTURE_ELABORATION_REPAIR1_SOURCE_API' and
         source_review.get('reviewed_commit', source_review.get('source_commit')) ==
         plan['compile_preparation_commit'], 'Exact independent source/API subject')
    for key, expected in contracts['source_api']['required_fields'].items():
        need(key in source_review and type(source_review[key]) is type(expected) and
             source_review[key] == expected, 'Independent source/API selector: ' + key)
    need(contracts['source_api']['actual_review'] == binding['source_api_review'] ==
         {'path': 'compile_source/independent_repair_source_API_review.json',
          'sha256': plan['source_api_review_sha256'],
          'bytes': (package / 'compile_source/independent_repair_source_API_review.json').stat().st_size},
         'Same genuine source/API evidence descriptor')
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
    need(source_inventory['schema'] == 'p196-native-lookup-clause-capture-import-inventory-v1' and
         source_inventory['accepted_import_module_count'] == 31 and
         source_inventory['pending_import_module_count'] == 0 and
         source_inventory['all_import_module_count'] == 31 and
         source_inventory['target_closure_module_count'] == 32 and
         source_inventory['pending_modules'] == [] and
         source_inventory['accepted_base_rows'] == 30 and
         source_inventory['source']['sha256'] == '2a979c57d94c2463bb9991a340207e2ad6ce2e4b30016b59396ca74a81fdd6a5' and
         source_inventory['source']['bytes'] == 22032 and
         source_inventory['prefix_full_acceptance']['sha256'] ==
         plan['actual_prefix_full_acceptance']['sha256'],
         'Exact reviewed source inventory with all thirty-one imports genuinely accepted')
    need(repaired_inventory['schema'] == 'p196-native-lookup-clause-capture-elaboration-repair1-import-inventory-v1' and
         repaired_inventory['status'] == 'ALL_IMPORTS_ACCEPTED_REPAIRED_TARGET_UNCOMPILED' and
         repaired_inventory['module'] == MODULE and
         repaired_inventory['source']['sha256'] == plan['source_sha256'] and
         repaired_inventory['source']['bytes'] == plan['source_bytes'] == 22119 and
         repaired_inventory['accepted_import_module_count'] == 31 and
         repaired_inventory['pending_import_module_count'] == 0 and
         repaired_inventory['all_import_module_count'] == 31 and
         repaired_inventory['target_closure_module_count'] == 32 and
         repaired_inventory['direct_p196_imports'] == source_inventory['direct_p196_imports'] and
         repaired_inventory['modules'] == source_inventory['modules'] and
         repaired_inventory['source_repair_index'] == 1 and
         repaired_inventory['original_source_sha256'] == source_inventory['source']['sha256'] and
         repaired_inventory['original_failed_compile_custody'] == '6e7035395102a90f7079499e920bedf7dcc1fc52' and
         binding['repaired_source_inventory_sha256'] == contracts['repaired_source_inventory']['sha256'],
         'Exact repaired source header with all thirty-one accepted canonical import rows unchanged')
    source_rows = source_inventory['modules']
    rows = inventory['modules']
    original_by_name = {row['module']: row for row in source_rows}
    by_name = {row['module']: row for row in rows}
    custody_by_name = {row['module']: row for row in custody_inventory['modules']}
    need(len(source_rows) == len(original_by_name) == 31 and len(rows) == len(by_name) == 31 and
         set(by_name) == set(original_by_name) and binding['prefix_import_record']['module'] in by_name and
         inventory['accepted_dependency_modules'] == 31 and
         inventory['required_dependency_modules'] == 31 and
         inventory['pending_full_dependency_modules'] == 0 and
         inventory['prospective_total_module_closure'] == 32 and inventory['module'] == MODULE and
         inventory['direct_p196_imports'] == source_inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.NativeEncodingCompleteness.PrefixAcceptanceContinuation'],
         'Exact thirty accepted base imports plus the same Prefix pair behind its FULL gate')
    pins, accepted_files = {}, {}
    aliases = {row['module']: row for row in inventory['source_path_aliases']}
    need(len(aliases) == 2 and inventory['source_path_aliases'] == binding['source_path_aliases'] and
         set(aliases) == {'P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseSemantics',
                         'P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules'},
         'Only the two explicit canonical path aliases')
    for name, row in by_name.items():
        is_prefix = name == binding['prefix_import_record']['module']
        source_row = binding['prefix_import_record'] if is_prefix else original_by_name[name]
        need(is_prefix or source_row == custody_by_name[name], 'Exact accepted base custody row')
        projected = dict(source_row)
        if name in aliases:
            alias = aliases[name]
            need(alias['source_from'] == source_row['source'] and alias['object_from'] == source_row['object'] and
                 alias['source_sha256'] == source_row['source_sha256'] and
                 alias['object_sha256'] == source_row['object_sha256'], 'Path alias preserves original bytes')
            projected['original_accepted_source_path'] = source_row['source']
            projected['original_accepted_object_path'] = source_row['object']
            projected['source'], projected['object'] = alias['source_to'], alias['object_to']
        need(row == projected and (is_prefix or verification['source_modules_sha256'][name] == row['source_sha256']),
             'Accepted base source/object row or exact actual Prefix compiled pair')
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
    strict_report = json.loads(read(package, contracts['prefix_strict_report']))
    prefix_row = binding['prefix_import_record']
    need(strict_report['schema'] == 'p196-native-prefix-acceptance-continuation-hosted-compiled-only-v1' and
         strict_report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and
         strict_report['module'] == prefix_row['module'] and
         strict_report['source_sha256'] == prefix_row['source_sha256'] and
         strict_report['object_sha256'] == prefix_row['object_sha256'] and
         strict_report['object_bytes'] == prefix_row['object_bytes'] and
         strict_report['compile_receipt_sha256'] == prefix_row['strict_compile_receipt_sha256'] and
         strict_report['complete_closure'] == pins and strict_report['accepted_dependencies'] == 30 and
         strict_report['old_import_compiles'] == strict_report['old_proof_replays'] == 0 and
         strict_report['official_replays'] == 0 and strict_report['full_kernel_acceptance'] is False,
         'Every required pair is exactly the original successful Prefix compile closure')
    need(import_receipt['schema'] == 'p196-native-lookup-clause-capture-accepted-imports-v1' and
         import_receipt['status'] == 'FROZEN_REQUIRED_SOURCE_OBJECT_IMPORTS_PREFIX_FULL_GATE_REQUIRED' and
         import_receipt['accepted_dependency_modules'] == 31 and import_receipt['required_dependency_modules'] == 31 and
         import_receipt['target_closure_modules'] == 32 and len(import_receipt['protected_files']) == 62 and
         {row['path']: row for row in import_receipt['protected_files']} == accepted_files,
         'Exact minimal accepted source/object protection receipt')
    destinations = requirements['destinations']
    contents = requirements['contents']
    protected = inputs['protected_files']
    need(requirements['required_paths'] == binding['protected_paths'] == plan['protected_paths'] == 81 and
         requirements['distinct_payloads'] == binding['distinct_payloads'] == len(contents) == 80 and
         len(destinations) == len({row['path'] for row in destinations}) == 81 and
         len(protected) == len({row['path'] for row in protected}) == 81 and
         requirements['accepted_dependencies'] == 31 and requirements['required_dependencies'] == inputs['dependency_count'] == 31 and
         requirements['target_closure'] == inputs['complete_closure_count'] == 32 and
         inputs['status'] == 'FROZEN_REQUIRED_IMPORT_BYTES_PREFIX_FULL_GATE_REQUIRED' and
         requirements['source_api_review_pending'] is inputs['source_api_review_pending'] is False,
         'Exact required inputs, thirty accepted base imports and the actual Prefix FULL gate')
    expected = dict(accepted_files)
    expected[str(ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean')] = {
        'path': str(ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean'),
        'sha256': COMPILER, 'bytes': 8880}
    expected[str(ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker')] = {
        'path': str(ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'),
        'sha256': CHECKER, 'bytes': 154840392}
    evidence_paths = [
        [
            "accepted_imports.json",
            "accepted_imports.json"
        ],
        [
            "accepted_dependencies/accepted_source_inventory.json",
            "reference/accepted_source_inventory.json"
        ],
        [
            "accepted_dependencies/native_cnf_verification.json",
            "reference/native_cnf_verification.json"
        ],
        [
            "accepted_dependencies/native_cnf_canonical_summary.json",
            "reference/native_cnf_canonical_summary.json"
        ],
        [
            "source_api_review.json",
            "compile_source/independent_source_API_review.json"
        ],
        [
            "accepted_dependencies/root_source_api_adoption.json",
            "reference/root_source_api_adoption.json"
        ],
        [
            "accepted_dependencies/prefix_strict_compile_receipt.json",
            "reference/prefix_strict/compile_receipt.json"
        ],
        [
            "accepted_dependencies/prefix_strict_compiled_only_report.json",
            "reference/prefix_strict/compiled_only_report.json"
        ],
        [
            "accepted_dependencies/prefix_strict_peer.json",
            "reference/prefix_strict/independent_strict_review.json"
        ],
        [
            "accepted_dependencies/prefix_strict_root.json",
            "reference/prefix_strict/root_strict_adoption.json"
        ],
        [
            "accepted_dependencies/prefix_full_gate.json",
            "prefix_full_gate.json"
        ],
        [
            "accepted_dependencies/repaired_source_inventory.json",
            "reference/repaired_source_inventory.json"
        ],
        [
            "source_api_review_repair1.json",
            "compile_source/independent_repair_source_API_review.json"
        ],
        [
            "original_failure/failure_review.json",
            "original_failure/failure_review.json"
        ],
        [
            "original_failure/compile_receipt.json",
            "original_failure/compile_receipt.json"
        ],
        [
            "original_failure/compiler.log",
            "original_failure/compiler.log"
        ],
        [
            "original_failure/failed_source.lean.txt",
            "original_failure/failed_source.lean.txt"
        ]
    ]
    for destination, source in evidence_paths:
        raw = (package / relative(source)).read_bytes()
        path = str(D / relative(destination))
        expected[path] = {'path': path, 'sha256': digest(raw), 'bytes': len(raw)}
    need({row['path']: row for row in protected} == expected and
         {row['path']: {key: row[key] for key in ('path', 'sha256', 'bytes')} for row in destinations} == expected,
         'Exactly sixty-two pair files, two tools, eleven original and six added repair evidence files')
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
    need(len(git_rows) == 50 and len(index['entries']) == 50 and
         {row['sha256']: row for row in index['entries']} == git_rows and
         index['git_tree'] == plan['checkout_payload_tree'] == transport['checkout']['git_tree'] and
         transport['checkout']['unique_payloads'] == 50 and
         transport['checkout']['index']['sha256'] == plan['checkout_payload_index_sha256'],
         'Every exact Git input is in the immutable checkout bundle')
    return {'schema': 'p196-native-lookup-clause-capture-actual-dependency-readback-v1',
            'status': 'PASS_EXACT_ACCEPTED_BASE_AND_PREFIX_FULL_IMPORT_BINDING',
            'accepted_dependency_modules': 31, 'complete_target_closure': 32,
            'protected_paths': 81, 'accepted_module_pins': pins,
            'source_api_review_sha256': plan['source_api_review_sha256'],
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0,
            'restoration_calls': 0, 'native_enablement': False}
