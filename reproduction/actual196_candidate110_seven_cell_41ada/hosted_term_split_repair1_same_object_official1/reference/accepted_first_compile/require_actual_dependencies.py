#!/usr/bin/env python3
"""Read only: bind the accepted Core closure before seven-cell restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'candidate110_seven_cell/term_split_repair1_compile'
MODULE = 'P196.FoldedDFAMonitor.NativeRefinements.Candidate110SevenCellObstruction'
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
    need(binding['schema'] == 'p196-candidate110-seven-cell-accepted-import-binding-v1' and
         binding['status'] == 'BOUND_ACCEPTED_CORE_IMPORTS' and
         binding['source_api_review_pending'] is False and
         binding['source_commit'] == plan['compile_preparation_commit'] ==
         contracts['source_api']['required_subject_commit'] and
         binding['module'] == MODULE and binding['source_sha256'] == plan['source_sha256'] and
         binding['source_bytes'] == plan['source_bytes'] == 4184,
         'Exact new source and accepted-dependency binding')
    need(contracts['schema'] == 'p196-candidate110-seven-cell-acceptance-contracts-v1' and
         contracts['source_api']['required_status'] == source_review['status'] ==
         'PASS_SEVENCELL_TERM_SPLIT_REPAIR_SOURCE_API' and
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
         root_review['independent_review']['commit'] == plan['source_api_review_commit'] and
         root_review['independent_review']['record']['sha256'] == plan['source_api_review_sha256'] and
         root_review['actual_object'] is None and root_review['source_compiler_calls'] == 0 and
         root_review['full_kernel_acceptance'] is False,
         'Genuine current source/API adoption without a preexisting target object')
    failure_contract = contracts['prior_failed_compile']
    failure = json.loads(read(package, failure_contract['verification']))
    failed_receipt = json.loads(read(package, failure_contract['receipt']))
    failed_log = read(package, failure_contract['log'])
    previous = json.loads(read(package, failure_contract['prior_requirements']))
    material = json.loads(read(package, failure_contract['material_derivation']))
    old_source = (package / 'history/accepted_parent_packet/compile_source/Candidate110SevenCellObstruction.lean.txt').read_bytes()
    current_source = (package / 'compile_source/Candidate110SevenCellObstruction.lean.txt').read_bytes()
    need(failure_contract['verification_commit'] == 'c3f57bf41233406fdcd767313bab3407b0a17095' and
         failure['status'] == 'VERIFIED_COMPILER_ERROR_UNAVAILABLE_BY_CONTRA_TACTIC' and
         failure['source'] == failure_contract['failed_source'] and
         failure['actual']['source_commit'] == failure_contract['failed_actual_source_commit'] ==
         '008df5cb5d0f7ca72c3b9fd9ab9a1e6a6977ffab' and
         failure['actual']['run_id'] == failure_contract['run_id'] == 52078474229 and
         failure['actual']['job_id'] == failure_contract['job_id'] == 161029332483 and
         failure['actual']['run_attempt'] == 1 and failure['returncode'] == 1 and
         failure['object'] is None and failure['accepted_mathematical_endpoints'] == 0 and
         failure['full_kernel_acceptance'] is False,
         'Exact closed failed original source, not a successful-source rerun')
    need(failure['original_requests'] == failure['decoder_invocations'] == 1 and
         failure['archive_requests'] == 0 and failure['original_and_decoder_scopes_permanently_closed'] is True and
         failure_contract['scopes_permanently_closed'] is True,
         'Prior original and decoder remain permanently closed')
    need(failed_receipt['status'] == 'COMPILER_ERROR' and failed_receipt['returncode'] == 1 and
         failed_receipt['source_sha256'] == failure['source']['sha256'] and
         failed_receipt['compiler_log_sha256'] == failure['compiler_log']['sha256'] == digest(failed_log) and
         failure_contract['receipt']['sha256'] == failure['compiler_receipt']['sha256'] and
         failed_receipt.get('object_sha256') is None and
         failed_receipt['protected_inputs_unchanged'] is True and
         failed_receipt['protected_inputs_before'] == failed_receipt['protected_inputs_after'] and
         len(failed_receipt['protected_inputs_before']) == 36 and
         failed_receipt['timeout_seconds'] == 60 and failed_receipt['virtual_memory_limit_bytes'] == 8589934592,
         'Genuine failed receipt and all prior compile protections retained')
    need(previous['required_paths'] == len(previous['destinations']) == 35 and
         previous['distinct_payloads'] == len(previous['contents']) == 35 and
         all(requirements['contents'].get(key) == value for key, value in previous['contents'].items()) and
         requirements['destinations'][:35] == previous['destinations'],
         'All thirty-five prior destinations and locators remain byte-identical')
    operation = material['operation']
    old_text, current_text = old_source.decode('utf-8'), current_source.decode('utf-8')
    need(digest(old_source) == failure['source']['sha256'] and len(old_source) == 3410 and
         digest(current_source) == plan['source_sha256'] and len(current_source) == 4184 and
         material['parent_source'] == failure['source'] and
         material['new_source']['sha256'] == plan['source_sha256'] and
         operation['occurrences'] == old_text.count(operation['old']) == 1 and
         old_text.replace(operation['old'], operation['new']) == current_text and
         plan['source_sha256'] != failure['source']['sha256'],
         'Exactly the reviewed material final-proof replacement')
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
    need(source_inventory['schema'] == 'p196-candidate110-seven-cell-import-inventory-v1' and
         source_inventory['accepted_import_module_count'] == 13 and
         source_inventory['target_closure_module_count'] == 14 and
         source_inventory['pending_import_module_count'] == 0 and
         source_inventory['source_sha256'] == plan['source_sha256'] and
         source_inventory['source_bytes'] == 4184, 'Exact accepted source inventory')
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
    need(requirements['required_paths'] == binding['protected_paths'] == plan['protected_paths'] == 44 and
         requirements['distinct_payloads'] == binding['distinct_payloads'] == len(contents) == 43 and
         len(destinations) == len({row['path'] for row in destinations}) == 44 and
         len(protected) == len({row['path'] for row in protected}) == 44 and
         requirements['accepted_dependencies'] == inputs['dependency_count'] == 13 and
         requirements['target_closure'] == inputs['complete_closure_count'] == 14 and
         inputs['status'] == 'FROZEN_ACCEPTED_IMPORTS_ONLY' and
         requirements['source_api_review_pending'] is inputs['source_api_review_pending'] is False,
         'Exact forty-four protected inputs, thirteen imports and current repair review')
    expected = {row['path']: {key: row[key] for key in ('path', 'sha256', 'bytes')}
                for row in previous['destinations']}
    need(all(expected.get(path) == row for path, row in accepted_files.items()),
         'All accepted pair identities remain in the prior protected map')
    evidence_paths = [
        ("accepted_imports.json", "accepted_imports.json"),
        ("accepted_dependencies/accepted_source_inventory.json", "reference/accepted_source_inventory.json"),
        ("source_api_review.json", "compile_source/independent_source_API_review.json"),
        ("source_Root_API_review.json", "reference/current_Root_source_API_review.json"),
        ("reviewed_input/Candidate110SevenCellObstruction.lean.txt", "compile_source/Candidate110SevenCellObstruction.lean.txt"),
        ("prior_failed_compile/verification.json", "reference/prior_failure_verification.json"),
        ("prior_failed_compile/receipt.json", "reference/prior_failed_compiler_receipt.json"),
        ("prior_failed_compile/compiler.log", "reference/prior_failed_compiler.log"),
        ("reviewed_input/material_derivation.json", "reference/current_material_derivation.json")]
    for destination, source in evidence_paths:
        raw = (package / relative(source)).read_bytes()
        path = str(D / relative(destination))
        need(path not in expected, 'Fresh current repair evidence destination')
        expected[path] = {'path': path, 'sha256': digest(raw), 'bytes': len(raw)}
    need({row['path']: row for row in protected} == expected and
         {row['path']: {key: row[key] for key in ('path', 'sha256', 'bytes')} for row in destinations} == expected,
         'Exactly all thirty-five prior files plus nine current repair evidence files')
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
    need(len(git_rows) == 28 and len(index['entries']) == 28 and
         {row['sha256']: row for row in index['entries']} == git_rows and
         index['git_tree'] == plan['checkout_payload_tree'] == transport['checkout']['git_tree'] and
         transport['checkout']['unique_payloads'] == 28 and
         transport['checkout']['index']['sha256'] == plan['checkout_payload_index_sha256'],
         'Every exact Git input is in the immutable checkout bundle')
    return {'schema': 'p196-candidate110-seven-cell-actual-dependency-readback-v1',
            'status': 'PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING',
            'accepted_dependency_modules': 13, 'complete_target_closure': 14,
            'protected_paths': 44, 'accepted_module_pins': pins,
            'source_api_review_sha256': plan['source_api_review_sha256'],
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0,
            'restoration_calls': 0, 'native_enablement': False}
