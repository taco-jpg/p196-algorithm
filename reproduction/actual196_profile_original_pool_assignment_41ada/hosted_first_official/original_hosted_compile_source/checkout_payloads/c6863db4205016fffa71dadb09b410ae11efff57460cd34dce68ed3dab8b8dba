#!/usr/bin/env python3
"""Read only: require the accepted Numeric FULL dependency before restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileExistingPoolKeyBridge'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
BOUNDARY_SHA = '78665d03bedc7b191ce662afc6c50081304dc5cc8194c4643aa623da37405fec'
INVENTORY_SHA = '0cfaaecdd695439aefdda4c8c559e448d9198aaa5f50d972c585788c055364ec'
BASE_REQUIREMENTS_SHA = '880b92f13a6e9efe9330b79a32ae374403caecd7e799169d9380b85260bfa42f'
IMPORT_PINS_SHA = 'fa6aa702b1a9f5fff66be51b615bba9becfd88b81fc1854c257cca86e4279647'
SOURCE_REVIEW_SHA = '730d12e7f4c672959b88bb678b30643c98971b3518511ecb43309475341bdab9'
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

def audit(raw, endpoints):
    text, position, observed = raw.decode('utf-8'), 0, {}
    pattern = re.compile(
        r"\s*'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*")
    while position < len(text):
        match = pattern.match(text, position)
        need(match is not None, 'Unexpected original axiom-audit text')
        name, values = match.groups()
        axioms = [] if values is None else [v.strip() for v in values.split(',') if v.strip()]
        need(name not in observed and len(axioms) == len(set(axioms)) and
             set(axioms) <= ALLOWED_AXIOMS, 'Unique allowed endpoint axioms')
        observed[name] = axioms
        position = match.end()
    need(list(observed) == endpoints, 'Exact ordered original endpoint audit')
    return observed

def add_protected(destination, records):
    need(type(records) is dict, 'Original protected map required')
    for name, pin in records.items():
        need(type(name) is str and type(pin) is str and
             re.fullmatch('[0-9a-f]{64}', pin) is not None, 'Actual protected identity')
        path = Path(name)
        if not path.is_absolute():
            path = ROOT / relative(name)
        need(path.is_relative_to(ROOT) and '..' not in path.parts and
             '\\' not in name, 'Original protected workspace path')
        key = str(path)
        need(key not in destination or destination[key] == pin,
             'Conflicting original protected file')
        destination[key] = pin

def accepted_primary_view(group, original, acceptance, contract):
    """Read the exact Root-adopted Numeric schema; preserve both original records."""
    need(group == 'numeric' and original['schema'] == contract['primary_schema'] ==
         'p196-compact-numeric-original-full-result-v1' and
         original['status'] == contract['primary_status'] == 'PASS' and
         type(original['modules']) is list and len(original['modules']) == 1 and
         original['incomplete_modules'] == [] and
         acceptance['schema'] == 'p196-root-original-full-acceptance-v1' and
         acceptance['status'] == 'PASS_PROFILE_COMPACT_NUMERIC_CLAUSE_ORIGINAL_FULL_ACCEPTANCE' and
         acceptance['all_checks_pass'] is True and
         canonical(acceptance['module']) == canonical(original['modules'][0]) and
         acceptance['accepted_dependency_modules'] == 85 and acceptance['logical_module_count'] == 86 and
         acceptance['official_protected_entries'] == original['protected_file_count'] == 2272 and
         acceptance['source_recompiles'] == acceptance['accepted_import_replays'] ==
         acceptance['additional_compiler_calls'] == acceptance['additional_checker_calls'] ==
         acceptance['additional_proof_calls'] == 0,
         'Genuine original Numeric full acceptance and unchanged module record')
    need(original['original_official_run'] == acceptance['original_run_id'] == 51865313578 and
         original['original_official_job'] == acceptance['original_job_id'] == 160349547941 and
         original['source_commit'] == acceptance['original_source_commit'] ==
         '083a90daabd19a0142898227899d078bfd7e67e7' and
         original['original_official_attempt'] == acceptance['original_attempt'] == 1 and
         original['modules'][0]['first_official_replay'] is True and
         original['modules'][0]['prior_interrupted_official_attempts'] == 0,
         'Exact already completed original Numeric run, never a new replay')
    primary = dict(original)
    primary['incomplete_modules'] = 0
    return primary

def prior_failure(package, plan, base):
    contract = pinned_json(package, 'original_failure_contract.json', plan['original_failure_contract_sha256'])
    need(contract['schema'] == 'p196-existing-pool-congruence-repair1-original-failure-contract-v1' and
         contract['status'] == 'ORIGINAL_COMPILE_FAILURE_CLOSED_CHANGED_SOURCE_ONLY' and
         contract['original_activation_commit'] == '8d5cd32a51e0cdd24564e828ae5908cd68ad5852' and
         contract['original_run_id'] == 51882009477 and contract['original_job_id'] == 160403319876 and
         contract['original_attempt'] == 1 and contract['original_compiler_calls'] == 1 and
         contract['new_target_compile_ordinal'] == plan['new_target_compile_ordinal'] == 2 and
         contract['changed_source_compile_ordinal'] == plan['changed_source_compile_ordinal'] == 1 and
         contract['original_intake_closed'] is True and contract['failed_elaboration_sorryAx_rejected'] is True and
         contract['actual_prior_object'] is None and
         contract['new_source']['sha256'] == plan['source_sha256'] != contract['original_source']['sha256'],
         'Only the independently reviewed changed-source continuation is allowed')
    records = contract['records']
    need(set(records) == {'verification.json', 'receipt.json', 'compiler.log', 'source.lean.snapshot'},
         'Exact four retained original failure bodies')
    raw = {name: read(package, descriptor) for name, descriptor in records.items()}
    verification = json.loads(raw['verification.json'])
    receipt = json.loads(raw['receipt.json'])
    need(verification['schema'] == 'p196-existing-pool-original-first-compile-failure-verification-v1' and
         verification['status'] == 'COMPILER_ERROR_UNAVAILABLE_CONGRUENCE_API_NO_OBJECT' and
         verification['source_commit'] == contract['original_activation_commit'] and
         verification['run_id'] == contract['original_run_id'] and verification['job_id'] == contract['original_job_id'] and
         verification['attempt'] == 1 and verification['source_sha256'] ==
         contract['original_source']['sha256'] == '6030d913f41120c21c4618c71d3e9d528da962dac06bcdb6235bfa8c603bbcbc' and
         verification['source_bytes'] == contract['original_source']['bytes'] == 11932 and
         verification['actual_target_compiler_calls'] == 1 and
         verification['old_import_compiles'] == verification['old_proof_replays'] == verification['official_replays'] == 0 and
         verification['original_log_acquisitions'] == verification['original_decoder_invocations'] == 1 and
         verification['original_intake_closed'] is True and verification['artifact_unread'] is True and
         verification['actual_object'] is None and verification['compiled_only_report'] is None and
         verification['independent_full_acceptance'] is False and verification['failed_elaboration_sorryAx_rejected'] is True,
         'Original failed elaboration is retained and is not accepted proof evidence')
    for name, key in [('receipt.json', 'compiler_receipt'), ('compiler.log', 'compiler_log'),
                      ('source.lean.snapshot', 'source_snapshot')]:
        need(verification[key]['sha256'] == records[name]['sha256'] and
             verification[key]['bytes'] == records[name]['bytes'], 'Failure record binds every original byte')
    need(receipt['schema'] == 'p196-owned-new-module-local-compile-v2' and receipt['module'] == MODULE and
         receipt['status'] == 'COMPILER_ERROR' and type(receipt['returncode']) is int and receipt['returncode'] == 1 and
         receipt['source_sha256'] == contract['original_source']['sha256'] and
         receipt['compiler_sha256'] == COMPILER and receipt['timeout_seconds'] == 60 and
         receipt['virtual_memory_limit_bytes'] == 8589934592 and
         receipt['official_replay'] is False and receipt['old_import_build'] is False and
         receipt['compiler_log_sha256'] == records['compiler.log']['sha256'] and
         'object_sha256' not in receipt and receipt['protected_inputs_unchanged'] is True,
         'Exact original strict failed attempt, same limits and no object')
    expected = {row['path']: row['sha256'] for row in base['destinations']}
    target = str(ROOT / 'anchored_successor_normalization/native/lean' /
                 Path(*MODULE.split('.')).with_suffix('.lean'))
    need(len(expected) == len(base['destinations']) == 2350 and target not in expected,
         'Every original accepted input is preserved separately from the failed target')
    expected[target] = contract['original_source']['sha256']
    need(len(expected) == verification['compile_protection_entries'] == 2351 and
         canonical(receipt['protected_inputs_before']) == canonical(expected) ==
         canonical(receipt['protected_inputs_after']) and verification['all_protections_unchanged'] is True,
         'Original complete 2351-entry failure map is unchanged')
    need(digest(raw['source.lean.snapshot']) == contract['original_source']['sha256'] and
         len(raw['source.lean.snapshot']) == 11932 and
         "unknown identifier 'congrArg₂'" in raw['compiler.log'].decode('utf-8'),
         'The retained source and concrete unavailable-API diagnostic match')
    return contract

def require_dependencies(package, plan):
    boundary = pinned_json(package, 'reference/original_source_record.json', BOUNDARY_SHA)
    original = pinned_json(package, 'reference/accepted_numeric_import_inventory.json', INVENTORY_SHA)
    source_inventory = pinned_json(package, 'reference/accepted_dependency_inventory.json', IMPORT_PINS_SHA)
    base = pinned_json(package, 'reference/accepted_first_compile_requirements.json', BASE_REQUIREMENTS_SHA)
    source_review = pinned_json(package, 'compile_source/independent_source_API_review.json', SOURCE_REVIEW_SHA)
    binding = pinned_json(package, 'dependency_binding.json', plan['dependency_binding_sha256'])
    contracts = pinned_json(package, 'acceptance_contracts.json', plan['acceptance_contracts_sha256'])
    inventory = pinned_json(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    inputs = pinned_json(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    requirements = pinned_json(package, 'requirements.json', plan['requirements_sha256'])
    failure = prior_failure(package, plan, base)
    direct = ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause']
    need(source_inventory['schema'] == 'p196-existing-pool-congruence-repair1-import-inventory-v1' and
         source_inventory['status'] == 'ACCEPTED86_DEPENDENCIES_CHANGED_SOURCE_UNCOMPILED' and
         source_inventory['module'] == MODULE and
         source_inventory['source_sha256'] == plan['source_sha256'] and source_inventory['source_bytes'] == 12160 and
         type(source_inventory['accepted_dependency_modules']) is int and
         source_inventory['accepted_dependency_modules'] == 86 and
         type(source_inventory['prospective_total_module_closure']) is int and
         source_inventory['prospective_total_module_closure'] == 87 and
         source_inventory['direct_p196_imports'] == direct and
         source_inventory['old_import_compiles'] == source_inventory['old_import_replays'] ==
         source_inventory['target_compile_calls'] == 0,
         'Exact original 86 accepted dependency identities and fresh target')
    source_pins = source_inventory['modules']
    need(binding['status'] == contracts['status'] == 'BOUND_ACTUAL_NUMERIC_ACCEPTANCE' and
         binding['module'] == contracts['module'] == MODULE and
         type(binding['dependency_count']) is int and binding['dependency_count'] == 86 and
         type(binding['complete_closure_count']) is int and binding['complete_closure_count'] == 87 and
         set(binding['groups']) == set(contracts['groups']) == {'numeric'} and
         contracts['currently_accepted_dependencies'] == 86 and contracts['pending_dependencies'] == 0,
         'Only the genuine accepted Numeric FULL dependency is bound')
    need(boundary['schema'] == 'p196-existing-pool-congruence-repair1-source-record-v1' and
         boundary['status'] == 'CHANGED_SOURCE_UNCOMPILED_INDEPENDENT_SOURCE_API_REVIEW_PENDING' and
         boundary['module'] == MODULE and boundary['accepted_imports'] == 86 and boundary['closure'] == 87 and
         boundary['source_sha256'] == plan['source_sha256'] == contracts['source_sha256'] and
         boundary['source_bytes'] == plan['source_bytes'] == contracts['source_bytes'] == 12160 and
         boundary['endpoint_count'] == 3 and boundary['qualified_endpoints'] == plan['endpoints'] and
         boundary['endpoint_types_unchanged'] is True and boundary['all_definitions_unchanged'] is True and
         boundary['only_changed_theorem_body'] == 'physical_clause_is_numeric' and boundary['added_imports'] == [] and
         boundary['original_failure_commit'] == '14b434a7485ad169a521faf2e1d315b72c96bfe6' and
         boundary['original_compile_run'] == 51882009477 and boundary['original_compile_job'] == 160403319876 and
         boundary['original_intake_closed'] is True and
         boundary['original_failure'] == 'COMPILER_ERROR_UNAVAILABLE_CONGRUENCE_API_NO_OBJECT' and
         boundary['concrete_pool_snapshot_bound'] is False and boundary['full_native_cnf_correspondence_claimed'] is False and
         boundary['actual_object'] is None and boundary['official_acceptance'] is None and
         boundary['compiler_calls'] == boundary['checker_calls'] == boundary['proof_calls'] == 0,
         'Exact changed-source boundary; historical pending caption is preserved')
    need(source_review['status'] == 'PASS_PROFILE_EXISTING_POOL_KEY_BRIDGE_CONGRUENCE_REPAIR1_SOURCE_API' and
         source_review['reviewed_commit'] == source_review['source_commit'] == contracts['source_boundary_commit'] ==
         'c3f97088dea0d1ce8c940561c39e76b869dc8f1a' and
         source_review['source_sha256'] == plan['source_sha256'] and source_review['source_bytes'] == 12160 and
         source_review['accepted_dependency_modules'] == 86 and
         source_review['prospective_total_module_closure'] == 87 and
         source_review['endpoint_count'] == 3 and source_review['qualified_endpoints'] == plan['endpoints'] and
         source_review['endpoint_plan_sha256'] == 'b685d2849f5de8268ac49f0fbdeca246fba3babd9acc51923772110e29248a86' and
         source_review['import_inventory_sha256'] == IMPORT_PINS_SHA and
         source_review['original_failure_verification']['sha256'] ==
         '933137c9ee72e74f177f9161a10812c3ce54c4d33ef7e43a2e3fa72998058213' and
         source_review['source_only'] is True and source_review['execution_authorized'] is False and
         source_review['actual_pool_bound'] is False and
         source_review['actual_python_execution_equivalence_claimed'] is False and
         source_review['full_native_cnf_correspondence_claimed'] is False and
         source_review['compile_calls'] == source_review['checker_calls'] ==
         source_review['proof_calls'] == source_review['original_intake_calls'] == 0 and
         contracts['source_API_review']['sha256'] == plan['source_api_review_sha256'] == SOURCE_REVIEW_SHA,
         'Genuine independent repair verdict, without actual pool or native enablement')
    need(original['status'] == 'BOUND_ACTUAL_ACCEPTED_DEPENDENCIES' and
         original['module'] == contracts['groups']['numeric']['module'] and
         original['source_sha256'] == contracts['groups']['numeric']['source_sha256'] and
         original['source_bytes'] == 12883 and original['accepted_dependency_modules'] == 85 and
         original['prospective_total_module_closure'] == 86 and
         type(source_pins) is list and len(source_pins) == 86,
         'Exact accepted Numeric parent inventory and completed 86-pair source boundary')
    reviewed_pairs = {row['module']: {'source': row['source_sha256'], 'object': row['object_sha256']}
                      for row in source_pins}
    need(len(reviewed_pairs) == 86, 'Unique reviewed source-pair inventory')
    need(inventory['status'] == 'BOUND_ACTUAL_ACCEPTED_DEPENDENCIES' and
         inventory['module'] == MODULE and inventory['source_sha256'] == plan['source_sha256'] and
         inventory['source_bytes'] == 12160 and
         inventory['direct_p196_imports'] == inventory['direct_imports'] == direct and
         type(inventory['accepted_dependency_modules']) is int and inventory['accepted_dependency_modules'] == 86 and
         type(inventory['prospective_total_module_closure']) is int and inventory['prospective_total_module_closure'] == 87 and
         inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,
         'Only accepted Numeric extends the original 85-module graph')
    pairs, protected = {}, {}
    for group in ('numeric',):
        desc, contract = binding['groups'][group], contracts['groups'][group]
        need(set(desc) == {'primary', 'official', 'invocation', 'compile', 'compiler_log',
                           'kernel_log', 'audit_log', 'audit_query', 'independent_review'},
             'Complete original proof evidence')
        raw = {key: read(package, value) for key, value in desc.items()}
        primary, official, invocation, compile_receipt = (
            json.loads(raw[key]) for key in ('primary', 'official', 'invocation', 'compile'))
        acceptance = json.loads(raw['independent_review'])
        primary = accepted_primary_view(group, primary, acceptance, contract)
        acceptance = {**acceptance, **acceptance['module']}
        need(type(contract['primary_sha256']) is str and
             re.fullmatch('[0-9a-f]{64}', contract['primary_sha256']) is not None and
             desc['primary']['sha256'] == contract['primary_sha256'] and
             desc['independent_review']['sha256'] == contract['independent_review_sha256'] and
             type(acceptance['status']) is str and acceptance['status'].startswith('PASS_') and
             acceptance['primary_sha256'] == contract['primary_sha256'] and
             acceptance['source_sha256'] == contract['source_sha256'] and
             acceptance['object_sha256'] == contract['object_sha256'] and
             acceptance['official_receipt_sha256'] == desc['official']['sha256'] and
             acceptance['invocation_receipt_sha256'] == desc['invocation']['sha256'],
             'Exact independent original acceptance and primary identity')
        if contract['primary_sha256'] is not None:
            need(desc['primary']['sha256'] == contract['primary_sha256'], 'Existing accepted primary remains exact')
        if contract['compile_receipt_sha256'] is not None:
            need(desc['compile']['sha256'] == contract['compile_receipt_sha256'], 'Original successful compile receipt remains exact')
        for key, expected in (('module_count', 1), ('fresh_kernel_replays', 1),
                              ('fresh_endpoint_audits', len(contract['endpoints'])),
                              ('incomplete_modules', 0),
                              ('accepted_dependency_modules', contract['accepted_dependencies']),
                              ('accepted_dependency_compiles', 0), ('accepted_dependency_replays', 0),
                              ('source_recompiles_during_official_gate', 0)):
            need(type(primary[key]) is int and primary[key] == expected, 'Actual accepted count: ' + key)
        need(primary['status'] == 'PASS' and primary['compiler_sha256'] == COMPILER and
             primary['checker_sha256'] == CHECKER and primary['helper_sha256'] == HELPER and
             len(primary['modules']) == 1, 'Actual accepted tools and one target')
        row = primary['modules'][0]
        need(row['module'] == contract['module'] and row['source_sha256'] == contract['source_sha256'] and
             row['endpoints'] == contract['endpoints'] and
             re.fullmatch('[0-9a-f]{64}', row['object_sha256']) is not None and
             type(row['object_bytes']) is int and row['object_bytes'] >= 64,
             'Actual target source, object and ordered endpoints')
        if contract['object_sha256'] is not None:
            need(row['object_sha256'] == contract['object_sha256'] and
                 row['object_bytes'] == contract['object_bytes'], 'Existing genuine compiled object preserved')
        expected_closure = dict(primary['accepted_module_pins'])
        need(len(expected_closure) == contract['accepted_dependencies'] and
             row['module'] not in expected_closure, 'Accepted imports exclude the new target')
        expected_closure[row['module']] = {'source': row['source_sha256'], 'object': row['object_sha256']}
        need(official['status'] == invocation['status'] == 'PASS' and
             official['module'] == invocation['module'] == row['module'] and
             canonical(official['before']) == canonical(official['after']) == canonical(expected_closure) ==
             canonical(invocation['expected_closure']) and
             canonical(invocation['protected_before']) == canonical(invocation['protected_after']),
             'Original same-object replay and unchanged complete closure')
        need(official['source_recompile'] is False and invocation['source_recompile'] is False and
             type(invocation['accepted_import_replays']) is int and invocation['accepted_import_replays'] == 0 and
             type(invocation['official_replays']) is int and invocation['official_replays'] == 1 and
             type(invocation['fresh_endpoint_audits']) is int and
             invocation['fresh_endpoint_audits'] == len(contract['endpoints']) and
             official['address_space_limit_bytes'] == 8 * 1024**3 and
             official['timeout_per_step'] == 1200 and official['endpoints'] == contract['endpoints'] and
             invocation['official_receipt_sha256'] == row['official_receipt_sha256'] == desc['official']['sha256'] and
             row['invocation_receipt_sha256'] == desc['invocation']['sha256'] and
             primary['plan_sha256'] == invocation['plan_sha256'] == contract['plan_sha256'] and
             primary['wrapper_sha256'] == invocation['wrapper_sha256'] == contract['wrapper_sha256'] and
             invocation['helper_sha256'] == HELPER, 'Exact original official receipt chain')
        steps = official['steps']
        need([step['stage'] for step in steps] == ['official_kernel_replay', 'imported_axiom_audit'] and
             all(type(step['returncode']) is int and step['returncode'] == 0 for step in steps) and
             steps[0]['log_sha256'] == digest(raw['kernel_log']) and
             steps[1]['log_sha256'] == digest(raw['audit_log']), 'Both completed original stages')
        need(raw['kernel_log'].decode('utf-8').strip() == 'replaying ' + row['module'] and
             raw['audit_query'].decode('utf-8') == 'import ' + row['module'] + '\n' +
                 '\n'.join('#print axioms ' + e for e in contract['endpoints']) + '\n',
             'Exact original target and imported audit query')
        audited = audit(raw['audit_log'], contract['endpoints'])
        need(canonical(audited) == canonical(row['ordered_axiom_audit']) ==
             canonical(invocation['ordered_axiom_audit']), 'Original ordered allowed-axiom records')
        need(compile_receipt['status'] == 'COMPILER_SUCCESS' and
             type(compile_receipt['returncode']) is int and compile_receipt['returncode'] == 0 and
             compile_receipt['module'] == row['module'] and
             compile_receipt['source_sha256'] == row['source_sha256'] and
             compile_receipt['object_sha256'] == row['object_sha256'] and
             type(compile_receipt['object_bytes']) is int and compile_receipt['object_bytes'] == row['object_bytes'] and
             compile_receipt['virtual_memory_limit_bytes'] == 8 * 1024**3 and
             type(compile_receipt['timeout_seconds']) is int and 1 <= compile_receipt['timeout_seconds'] <= 1200 and
             compile_receipt['compiler_sha256'] == COMPILER and
             compile_receipt['compiler_log_sha256'] == digest(raw['compiler_log']) and
             row['compile_receipt_sha256'] == desc['compile']['sha256'] and
             compile_receipt['official_replay'] is False and compile_receipt['old_import_build'] is False and
             compile_receipt['protected_inputs_unchanged'] is True and
             canonical(compile_receipt['protected_inputs_before']) ==
             canonical(compile_receipt['protected_inputs_after']),
             'Original successful compiler/object evidence')
        for name, pair in expected_closure.items():
            need(set(pair) == {'source', 'object'} and
                 all(type(v) is str and re.fullmatch('[0-9a-f]{64}', v) is not None for v in pair.values()),
                 'Complete source/object identity')
            need(name not in pairs or canonical(pairs[name]) == canonical(pair), 'Conflicting shared dependency')
            pairs[name] = pair
        need(type(primary['protected_file_count']) is int and
             primary['protected_file_count'] == len(primary['protected_inputs']), 'Complete accepted report protection count')
        for records in (primary['protected_inputs'], invocation['protected_before'],
                        compile_receipt['protected_inputs_before'], primary.get('additional_protected_inputs', {})):
            add_protected(protected, records)

    original_rows = {row['module']: row for row in original['modules']}
    rows = {row['module']: row for row in inventory['modules']}
    recovered_rows = {row['module']: row for row in source_pins}
    need(len(original_rows) == 85 and len(rows) == len(pairs) == 86 and
         set(rows) == set(pairs) == set(reviewed_pairs) and
         set(rows) - set(original_rows) ==
         {contracts['groups']['numeric']['module']} and
         canonical(pairs) == canonical(reviewed_pairs),
         'Exactly the original 85 modules plus accepted Numeric')
    for name, previous in original_rows.items():
        row = rows[name]
        for key, value in previous.items():
            need(key in row and canonical(row[key]) == canonical(value),
                 'Frozen original import field changed: ' + name + ':' + key)
    for name, row in rows.items():
        need(canonical(pairs[name]) ==
             canonical({'source': row['source_sha256'], 'object': row['object_sha256']}),
             'Actual accepted pair exactly fills the original graph')
        need(type(row['object_bytes']) is int and row['object_bytes'] >= 64,
             'All imported objects have genuine sizes')
        expected = dict(recovered_rows[name])
        need(canonical(row) == canonical(expected), 'All 86 accepted import rows remain exact')
        add_protected(protected, {row['source']: row['source_sha256'], row['object']: row['object_sha256']})
    need(inputs['status'] == 'FROZEN_ACCEPTED_IMPORTS_ONLY' and inputs['module'] == MODULE and
         inputs['source_sha256'] == plan['source_sha256'] and
         type(inputs['dependency_count']) is int and inputs['dependency_count'] == 86 and
         type(inputs['complete_closure_count']) is int and inputs['complete_closure_count'] == 87 and
         inputs['import_inventory_sha256'] == plan['inventory_sha256'] and
         inputs['requirements_sha256'] == plan['requirements_sha256'] and
         inputs['old_import_compiles'] == inputs['old_import_replays'] == 0 and
         inputs['new_target_compile_executed'] is False, 'Exact new compile input boundary')
    actual = {}
    for row in inputs['protected_files']:
        need(row['path'] not in actual, 'No duplicate compile protection path')
        add_protected(actual, {row['path']: row['sha256']})
    need(type(plan['protected_paths']) is int and plan['protected_paths'] == 2356 and
         len(actual) == plan['protected_paths'], 'Actual complete protected count')
    need(base['required_paths'] == len(base['destinations']) == 2350 and
         base['distinct_payloads'] == len(base['contents']) == 1379,
         'Complete already reviewed first-compile restoration base')
    for row in base['destinations']:
        add_protected(protected, {row['path']: row['sha256']})
    for desc in binding['groups'].values():
        for record in desc.values():
            add_protected(protected, {str(ROOT / 'profile_existing_pool_key_bridge/first_compile' /
                                          relative(record['path'])): record['sha256']})
    add_protected(protected, {
        str(ROOT / 'profile_existing_pool_key_bridge/compile_repair_0001/source_api_review.json'): SOURCE_REVIEW_SHA})
    add_protected(protected, {
        str(ROOT / 'profile_existing_pool_key_bridge/compile_repair_0001_checkout/source_api_review.json'): SOURCE_REVIEW_SHA})
    for record in failure['records'].values():
        add_protected(protected, {str(ROOT / 'profile_existing_pool_key_bridge/compile_repair_0001' /
                                      relative(record['path'])): record['sha256']})
    need(canonical(actual) == canonical(protected),
         'Exact accepted Numeric base and actual-evidence protection union')
    destinations = requirements['destinations']
    restored = {row['path']: row['sha256'] for row in destinations}
    need(len(restored) == len(destinations) == len(actual) and
         canonical(restored) == canonical(actual) and
         requirements['required_paths'] == plan['protected_paths'] and
         requirements['accepted_dependencies'] == 86 and requirements['target_closure'] == 87 and
         type(plan['distinct_payloads']) is int and
         len(requirements['contents']) == requirements['distinct_payloads'] == plan['distinct_payloads'] and
         requirements['new_target_object_in_inputs'] is False,
         'Restoration covers exactly the complete new input map')
    for row in destinations:
        content = requirements['contents'][row['content_key']]
        need(row['sha256'] == row['content_key'] == content['sha256'] and
             type(row['bytes']) is int and row['bytes'] == content['bytes'], 'Exact restoration content binding')
    target_object = str(ROOT / 'anchored_successor_normalization/native/lean' /
                        Path(*MODULE.split('.')).with_suffix('.olean'))
    need(target_object not in actual, 'The new ExistingPoolKeyBridge object must not be supplied as an input')
    need(all(canonical(requirements['contents'][key]) == canonical(value) for key, value in base['contents'].items()),
         'Every original accepted content locator remains byte-exact')
    need(canonical(requirements['artifacts']) == canonical(base['artifacts']) and
         canonical(requirements['runtime']) == canonical(base['runtime']),
         'Original three artifact and runtime descriptors unchanged')
    return {'status': 'PASS_ACTUAL_NUMERIC_BINDING',
            'accepted_dependency_modules': 86, 'complete_target_closure': 87,
            'protected_paths': len(actual), 'accepted_module_pins': pairs,
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0}
