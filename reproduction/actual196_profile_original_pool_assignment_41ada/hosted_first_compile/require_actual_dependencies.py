#!/usr/bin/env python3
"""Read only: bind accepted ExistingPool FULL and NativeCNF objects before new restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_original_pool_assignment/first_compile'
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileOriginalPoolAssignment'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
BASE_INVENTORY_SHA = '6da74694434d5842a309beab9073a25f99cb64ddf417c18cb54fa7fd8c8fe3ff'
BASE_REQUIREMENTS_SHA = '18c219cdd44602d323b6957890841ab746cdc6dab0a2aa5a526fd07e0e8a5d0b'
SOURCE_REVIEW_SHA = 'c9683de0803e3ab7e6c1a65d9857fee76aa8c139097b7f9da4385982f0a1648d'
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

def require_dependencies(package, plan):
    binding = pinned_json(package, 'dependency_binding.json', plan['dependency_binding_sha256'])
    contracts = pinned_json(package, 'acceptance_contracts.json', plan['acceptance_contracts_sha256'])
    inventory = pinned_json(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    inputs = pinned_json(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    requirements = pinned_json(package, 'requirements.json', plan['requirements_sha256'])
    base_inventory = pinned_json(package, 'reference/accepted_parent_inventory.json', BASE_INVENTORY_SHA)
    base = pinned_json(package, 'reference/accepted_parent_requirements.json', BASE_REQUIREMENTS_SHA)
    source_review = pinned_json(package, 'compile_source/independent_source_API_review.json', SOURCE_REVIEW_SHA)
    historical_inventory = pinned_json(package, 'history/accepted_target_source/import_inventory.json',
                                       contracts['target']['source_inventory_sha256'])
    need(binding['schema'] == 'p196-original-pool-assignment-actual-parent-binding-v1' and
         binding['status'] == 'BOUND_ACTUAL_EXISTING_POOL_FULL_AND_NATIVE_CNF_NO_EXECUTION' and
         binding['contracts_sha256'] == plan['acceptance_contracts_sha256'] and
         contracts['schema'] == 'p196-original-pool-assignment-actual-parent-contracts-v1' and
         contracts['status'] == 'ALL_89_DEPENDENCIES_ACTUALLY_ACCEPTED_TARGET_UNCOMPILED' and
         contracts['module'] == MODULE and contracts['source_sha256'] == plan['source_sha256'] and
         contracts['source_bytes'] == plan['source_bytes'] == 7758,
         'Exact current accepted-parent contract')
    contract, target = contracts['existing_pool'], contracts['target']
    descriptors = binding['existing_pool']
    expected_roles = {'primary', 'full_acceptance', 'peer_review', 'official', 'invocation', 'compile',
                      'compiler_log', 'kernel_log', 'audit_log', 'audit_query', 'custody_manifest'}
    need(set(descriptors) == expected_roles, 'Exactly eleven retained ExistingPool evidence roles')
    raw = {role: read(package, record) for role, record in descriptors.items()}
    records = {role: json.loads(raw[role]) for role in
               ('primary', 'full_acceptance', 'peer_review', 'official', 'invocation', 'compile', 'custody_manifest')}
    primary, full, peer, official, invocation, compiled = (
        records[role] for role in ('primary', 'full_acceptance', 'peer_review', 'official', 'invocation', 'compile'))
    name = contract['module']
    need(name == 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileExistingPoolKeyBridge' and
         primary['schema'] == contract['primary_schema'] == 'p196-existing-pool-original-official-primary-verification-v1' and
         primary['status'] == contract['primary_status'] == 'PRIMARY_KERNEL_AND_IMPORTED_AUDIT_PASS_INDEPENDENT_FULL_PENDING' and
         full['schema'] == contract['full_acceptance_schema'] == 'p196-root-existing-pool-first-official-full-adoption-v1' and
         full['status'] == contract['full_acceptance_status'] == 'FULL_KERNEL_ACCEPTED_CONDITIONAL_EXISTING_POOL_BRIDGE' and
         peer['schema'] == contract['peer_schema'] == 'p196-independent-existing-pool-original-full-acceptance-v1' and
         peer['status'] == contract['peer_status'] == 'PASS_PROFILE_EXISTING_POOL_KEY_BRIDGE_ORIGINAL_FULL_ACCEPTANCE' and
         primary['all_checks_pass'] is full['all_checks_pass'] is peer['all_checks_pass'] is True and
         full['FULL'] is full['full_kernel_acceptance'] is full['independent_full_accepted'] is
         peer['full_kernel_acceptance'] is True,
         'Distinct original primary, independent peer and final Root FULL records')
    for key in ('module', 'source_commit', 'run_id', 'job_id', 'attempt', 'source_sha256',
                'object_sha256', 'object_bytes', 'compile_receipt_sha256', 'accepted_imports',
                'closure', 'raw_protections', 'normalized_protections', 'axioms',
                'original_log_requests', 'decoder_invocations', 'original_artifact_reads',
                'original_intake_closed', 'source_recompiles'):
        need(canonical(primary[key]) == canonical(full[key]), 'Root adoption preserves original field: ' + key)
    need(full['source_commit'] == contract['source_commit'] == peer['source_commit'] ==
         'a41b89b129f5ea88e884888491d94c9ecaaa73d9' and
         full['run_id'] == contract['run_id'] == peer['run_id'] == 51908696980 and
         full['job_id'] == contract['job_id'] == peer['job_id'] == 160488702469 and
         type(full['attempt']) is int and full['attempt'] == contract['attempt'] == peer['attempt'] == 1,
         'Exact completed original ExistingPool execution')
    for key in ('source_sha256', 'source_bytes', 'source_git_blob', 'object_sha256', 'object_bytes', 'object_git_blob'):
        need(full[key] == peer[key] == contract[key], 'Accepted unchanged source/object identity: ' + key)
    need(digest(raw['primary']) == contract['primary_sha256'] and
         full['peer_sha256'] == digest(raw['peer_review']) == contract['independent_peer_sha256'] and
         digest(raw['full_acceptance']) == contract['full_acceptance_sha256'] and
         digest(raw['custody_manifest']) == contract['custody_manifest_sha256'] and
         full['official_receipt_sha256'] == digest(raw['official']) == peer['official_receipt_sha256'] ==
         contract['official_receipt_sha256'] and
         digest(raw['invocation']) == peer['invocation_sha256'] == contract['official_invocation_sha256'] and
         full['compile_receipt_sha256'] == digest(raw['compile']) == peer['compile_receipt_sha256'] ==
         contract['compile_receipt_sha256'],
         'Actual FULL, peer and frozen contract bind original bytes')
    need(peer['module_count'] == 1 and peer['endpoint_count'] == contract['endpoint_count'] == 3 and
         full['accepted_imports'] == peer['accepted_dependencies'] == contract['accepted_dependencies'] == 86 and
         full['closure'] == peer['complete_target_closure'] == contract['closure'] == 87 and
         full['raw_protections'] == peer['actual_official_protection_entries'] == 3004 and
         full['normalized_protections'] == peer['normalized_protection_entries'] == 2832 and
         peer['official_replays'] == 1 and peer['fresh_imported_axiom_audits'] == 3 and
         full['all2357original_protections_preserved'] is peer['all_original_compile_protections_unchanged'] is True and
         full['source_recompiles'] == peer['source_recompiles'] == peer['old_import_compiles'] ==
         peer['old_proof_replays'] == 0 and full['original_intake_closed'] is True and
         full['original_log_requests'] == full['decoder_invocations'] == 1 and
         full['original_artifact_reads'] == 0,
         'Completed parent proof and closed original intake remain historical')
    need(official['status'] == invocation['status'] == 'PASS' and official['module'] == invocation['module'] == name and
         official['compiler_sha256'] == peer['compiler_sha256'] == contract['compiler_sha256'] == COMPILER and
         official['checker_sha256'] == peer['checker_sha256'] == contract['checker_sha256'] == CHECKER and
         invocation['helper_sha256'] == peer['helper_sha256'] == contract['helper_sha256'] == HELPER and
         invocation['plan_sha256'] == peer['official_plan_sha256'] == contract['actual_plan_sha256'] and
         invocation['wrapper_sha256'] == peer['wrapper_sha256'] == contract['actual_wrapper_sha256'] and
         invocation['official_receipt_sha256'] == digest(raw['official']) and
         official['source_recompile'] is False and invocation['source_recompile'] is False and
         invocation['accepted_import_replays'] == 0 and invocation['official_replays'] == 1 and
         invocation['fresh_endpoint_audits'] == 3 and
         official['address_space_limit_bytes'] == 8589934592 and official['timeout_per_step'] == 1200,
         'Exact original same-object receipt and invocation')
    need(official['before'] == official['after'] == invocation['expected_closure'] and
         len(official['before']) == 87 and official['before'][name] ==
         {'source': contract['source_sha256'], 'object': contract['object_sha256']} and
         invocation['protected_before'] == invocation['protected_after'] and
         len(invocation['protected_before']) == 3004,
         'Complete accepted closure and all raw original protection keys')
    endpoints = contract['endpoints']
    need(official['endpoints'] == full['endpoints'] == peer['endpoints'] == endpoints and len(endpoints) == 3,
         'Exact ordered completed ExistingPool endpoints')
    audited = audit(raw['audit_log'], endpoints)
    need(audited == invocation['ordered_axiom_audit'] == full['axioms'] == primary['axioms'] and
         raw['audit_query'] == ('import ' + name + '\n' +
                               ''.join('#print axioms ' + item + '\n' for item in endpoints)).encode() and
         raw['kernel_log'] == ('replaying ' + name + '\n').encode(),
         'Original imported query, audit text and kernel log')
    steps = official['steps']
    need(len(steps) == 2 and
         steps[0]['stage'] == 'official_kernel_replay' and steps[1]['stage'] == 'imported_axiom_audit' and
         all(type(step['returncode']) is int and step['returncode'] == 0 for step in steps) and
         steps[0]['log_sha256'] == digest(raw['kernel_log']) and
         steps[1]['log_sha256'] == digest(raw['audit_log']),
         'Both original successful commands and exact log identities')
    lean = ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean'
    checker = ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'
    need(steps[0]['command'] == contract['original_kernel_command'] == [str(checker), '--verbose', name] and
         steps[1]['command'] == contract['original_audit_command'] ==
         [str(lean), '-j1', '-s65536', '-DwarningAsError=true',
          str(ROOT / 'profile_existing_pool_key_bridge/compile_repair_0001_checkout/official_gate/transport_kernel_verification/ProfileExistingPoolKeyBridge/attempt_0001/AxiomAudit.lean')],
         'Exact previously completed checker and imported audit commands')
    target_source = ROOT / 'anchored_successor_normalization/native/lean' / Path(*name.split('.')).with_suffix('.lean')
    compiled_stage = Path('/tmp/p196_profile_existing_pool_key_bridge_compile_repair_0001_checkout_staging/ProfileExistingPoolKeyBridge/attempt_0001')
    need(compiled['schema'] == 'p196-owned-new-module-local-compile-v2' and
         compiled['status'] == 'COMPILER_SUCCESS' and type(compiled['returncode']) is int and compiled['returncode'] == 0 and
         compiled['module'] == name and compiled['source_sha256'] == contract['source_sha256'] and
         compiled['object_sha256'] == contract['object_sha256'] and compiled['object_bytes'] == contract['object_bytes'] and
         compiled['compiler_sha256'] == COMPILER and compiled['official_replay'] is False and compiled['old_import_build'] is False and
         compiled['timeout_seconds'] == 60 and compiled['virtual_memory_limit_bytes'] == 8589934592 and
         compiled['stage_path'] == contract['original_compile_stage'] == str(compiled_stage) and
         compiled['command'] == contract['original_compile_command'] ==
         [str(lean), '-j1', '-s262144', '-DwarningAsError=true', '-o',
          str(compiled_stage / 'module.olean'), str(target_source)] and
         compiled['protected_inputs_before'] == compiled['protected_inputs_after'] and
         compiled['protected_inputs_unchanged'] is True and len(compiled['protected_inputs_before']) == 2357 and
         compiled['compiler_log_sha256'] == digest(raw['compiler_log']) and
         audit(raw['compiler_log'], endpoints) == audited,
         'Original accepted strict compile is preserved, never invoked')
    need(source_review['status'] == target['source_api_status'] == 'PASS_PROFILE_ORIGINAL_POOL_ASSIGNMENT_SOURCE_API' and
         source_review['reviewed_commit'] == plan['compile_preparation_commit'] == target['source_commit'] ==
         '77ee8d5a5da482b5d5ec58fd8c99d77c4d7580af' and
         source_review['source_sha256'] == plan['source_sha256'] == target['source_sha256'] and
         source_review['source_bytes'] == plan['source_bytes'] == target['source_bytes'] == 7758 and
         source_review['module'] == MODULE and source_review['module_count'] == 1 and source_review['endpoint_count'] == 2 and
         source_review['qualified_endpoints'] == target['endpoints'] == plan['endpoints'] and
         source_review['endpoint_plan_sha256'] == target['endpoint_plan_sha256'] == plan['endpoint_plan_sha256'] and
         source_review['import_inventory_sha256'] == target['source_inventory_sha256'] and
         source_review['prospective_import_module_count'] == 89 and
         source_review['prospective_total_module_closure'] == 90 and
         source_review['execution_authorized'] is False and source_review['actual_object'] is None and
         source_review['actual_compile_receipt'] is None and source_review['actual_official_acceptance'] is None,
         'Historical exact source/API review; actual dependency adoption is separate')
    native = contracts['native_cnf']
    verification = json.loads(read(package, native['verification']))
    summary = json.loads(read(package, native['canonical_summary']))
    native_inventory = json.loads(read(package, native['source_inventory']))
    native_custody = json.loads(read(package, native['custody_inventory']))
    need(verification['schema'] == native['report_schema'] == 1 and
         verification['status'] == summary['status'] == 'passed' and
         verification['mode'] == summary['mode'] == 'changed' and
         verification['source_commit'] == summary['source_commit'] == native['source_commit'] and
         verification['requested_build_modules'] == native['requested_build_modules'] and
         set(verification['allowed_axioms']) == set(native['allowed_axioms']) == ALLOWED_AXIOMS and
         verification['errors'] == [], 'Original accepted NativeCNF verification')
    for phase in ('rules', 'build', 'kernel_replay', 'axioms'):
        need(verification['phases'][phase]['status'] == summary['phases'][phase]['status'] == 'passed',
             'Actual accepted NativeCNF phase: ' + phase)
    kernel = verification['phases']['kernel_replay']
    need(kernel == summary['phases']['kernel_replay'] and
         kernel['accepted_module_keys'] == native['accepted_module_keys'] and
         kernel['module_count'] == kernel['requested_replay_count'] == native['module_count'] == 2 and
         kernel['incomplete_count'] == kernel['accepted_unchanged_count'] == 0 and kernel['errors'] == [] and
         verification['phases']['rules']['errors'] == [] and verification['phases']['build']['returncode'] == 0 and
         verification['phases']['build']['selected_module_count'] == 2 and
         verification['phases']['axioms']['endpoint_entries_checked'] == native['endpoint_count'] == 26 and
         verification['phases']['axioms']['errors'] == [], 'Exact accepted NativeCNF proof boundary')
    rows = inventory['modules']
    by_name = {row['module']: row for row in rows}
    native_rows = {row['module']: row for row in native_inventory['modules']}
    custody_rows = {row['module']: row for row in native_custody['modules']}
    historical_rows = {row['module']: row for row in historical_inventory['modules']}
    direct = [name, 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules']
    need(inventory['status'] == 'ALL_ACTUAL_ACCEPTED_IMPORTS_NO_TARGET_OBJECT' and
         inventory['module'] == MODULE and inventory['source_sha256'] == plan['source_sha256'] and
         inventory['source_bytes'] == 7758 and len(rows) == len(by_name) == 89 and
         inventory['accepted_dependency_modules'] == 89 and inventory['prospective_total_module_closure'] == 90 and
         inventory['direct_p196_imports'] == inventory['direct_imports'] == direct and
         len(base_inventory['modules']) == base_inventory['accepted_dependency_modules'] == 86 and
         base_inventory['prospective_total_module_closure'] == 87 and
         all(canonical(by_name[row['module']]) == canonical(row) for row in base_inventory['modules']) and
         len(historical_rows) == 89 and set(historical_rows) == set(by_name) and
         historical_inventory['source_sha256'] == plan['source_sha256'] and
         historical_inventory['source_bytes'] == 7758,
         'Exact 86 accepted base rows, three actual additions and preserved source snapshot')
    need(len(native_rows) == len(native_inventory['modules']) == 30 and
         len(custody_rows) == len(native_custody['modules']) == 89 and
         set(custody_rows) == set(by_name) and
         native_custody['schema'] == 'p196-original-pool-assignment-source-dependency-inventory-v1' and
         native_custody['status'] == 'SOURCE_DEPENDENCY_CLAUSERULES_CUSTODY_BOUND_EXISTINGPOOL_PENDING' and
         native_custody['module'] == MODULE and
         native_custody['source_sha256'] == plan['source_sha256'] and
         native_custody['source_bytes'] == 7758 and
         native_custody['direct_p196_imports'] == direct and
         type(native_custody['accepted_source_bound_import_modules']) is int and
         native_custody['accepted_source_bound_import_modules'] == 88 and
         type(native_custody['available_accepted_source_object_pairs']) is int and
         native_custody['available_accepted_source_object_pairs'] == 88 and
         native_custody['prospective_import_module_count'] == 89 and
         native_custody['prospective_total_module_closure'] == 90 and
         native_custody['all_actual_object_carriers_bound'] is False and
         native_custody['pending_import_modules'] == native_custody['pending_new_original_objects'] == [name] and
         native_custody['missing_original_object_carriers'] == [] and
         native_custody['original_86_rows_unchanged'] is True and
         all(type(native_custody[key]) is int and native_custody[key] == 0 for key in
             ('old_import_compiles', 'old_import_replays', 'target_compile_calls', 'target_official_calls')),
         'Exact historical 88-bound plus singleton-pending custody; current acceptance is separate')
    pending_row = custody_rows[name]
    need(all(key in pending_row and pending_row[key] is None for key in
             ('object_sha256', 'object_bytes', 'object_git_blob', 'actual_strict_acceptance', 'actual_full_acceptance')) and
         pending_row['source_status'] == 'REPAIRED_SOURCE_API_PEER_PASSED_STRICT_AND_FULL_PENDING' and
         pending_row['source_recompile'] is pending_row['import_replay'] is False and
         all(pending_row[key] == by_name[name][key] for key in
             ('source_sha256', 'source_bytes', 'source_git_blob', 'direct_p196_imports')) and
         {module for module, row in custody_rows.items()
          if row['object_sha256'] is None or row['object_bytes'] is None} == {name},
         'Only the historical ExistingPool object and acceptance fields are unresolved')
    for module, row in custody_rows.items():
        if module != name:
            need(type(row['object_sha256']) is str and
                 re.fullmatch('[0-9a-f]{64}', row['object_sha256']) is not None and
                 type(row['object_bytes']) is int and row['object_bytes'] > 0 and
                 all(row[key] == by_name[module][key] for key in
                     ('source_sha256', 'source_bytes', 'object_sha256', 'object_bytes', 'direct_p196_imports')),
                 'Every historically bound pair remains the same accepted current pair: ' + module)
    for module, row in native_rows.items():
        projected = custody_rows[module]
        need(all(row[key] == projected[key] for key in
                 ('module', 'source_sha256', 'source_bytes', 'object_sha256', 'object_bytes', 'direct_p196_imports')) and
             verification['source_modules_sha256'][module] == row['source_sha256'] and
             all(by_name[module][key] == row[key] for key in
                 ('source_sha256', 'source_bytes', 'object_sha256', 'object_bytes', 'direct_p196_imports')),
             'Every accepted NativeCNF source/object pair is exact: ' + module)
        if module in native['accepted_module_keys']:
            need(row['accepted_module_key'] == projected['accepted_module_key'] ==
                 by_name[module]['accepted_module_key'] == native['accepted_module_keys'][module] and
                 row['object_git_blob'] == projected['object_git_blob'] == by_name[module]['object_git_blob'] and
                 row['source_git_blob'] == projected['source_git_blob'] == by_name[module]['source_git_blob'] and
                 row['source_bound_verified_head'] == native['source_commit'] and
                 row['source_recompile'] is row['import_replay'] is False,
                 'Original accepted NativeCNF module key and raw object carrier')
    parent = by_name[name]
    need(parent['source_sha256'] == contract['source_sha256'] and parent['source_bytes'] == contract['source_bytes'] and
         parent['object_sha256'] == contract['object_sha256'] and parent['object_bytes'] == contract['object_bytes'] and
         parent['source_git_blob'] == contract['source_git_blob'] and parent['object_git_blob'] == contract['object_git_blob'] and
         parent['source'] == str(target_source.relative_to(ROOT)) and
         parent['object'] == str(target_source.with_suffix('.olean').relative_to(ROOT)) and
         parent['direct_p196_imports'] == base_inventory['direct_p196_imports'] and
         parent['source_recompile'] is parent['import_replay'] is False,
         'Genuine ExistingPool FULL object is the direct accepted import')
    aliases = inventory['source_path_aliases']
    need(aliases == contracts['source_path_aliases'] == binding['source_path_aliases'] and len(aliases) == 3 and
         len({row['module'] for row in aliases}) == 3, 'Three explicit canonical runtime path aliases')
    for row in aliases:
        old, current = historical_rows[row['module']], by_name[row['module']]
        need(row['source_from'] == old['source'] and row['object_from'] == old['object'] and
             row['source_to'] == current['source'] and row['object_to'] == current['object'] and
             row['source_sha256'] == current['source_sha256'] == old['source_sha256'] and
             row['object_sha256'] == current['object_sha256'] and
             (old['object_sha256'] is None or old['object_sha256'] == current['object_sha256']),
             'Historical unresolved object slots adopted without changing source identity')
    reached, pending = set(), list(direct)
    while pending:
        current = pending.pop()
        if current in reached:
            continue
        need(current in by_name and current != MODULE, 'Every transitive dependency is already accepted')
        reached.add(current)
        pending.extend(by_name[current]['direct_p196_imports'])
    pairs = {row['module']: {'source': row['source_sha256'], 'object': row['object_sha256']} for row in rows}
    need(reached == set(by_name) and pairs == binding['accepted_module_pins'] and
         all(pairs[module] == pin for module, pin in official['before'].items()) and
         set(pairs) == set(official['before']) | set(native_rows),
         'Exact accepted union: 87 ExistingPool closure plus 30 NativeCNF with 28 shared modules')
    protected = {}
    add_protected(protected, invocation['protected_before'])
    need(len(protected) == 2832, 'All 3004 original spellings normalize without a conflict')
    for path, pin in compiled['protected_inputs_before'].items():
        need(protected.get(path) == pin, 'Every original ExistingPool compile protection remains exact')
    need(base['required_paths'] == len(base['destinations']) == 2832 and
         base['distinct_payloads'] == len(base['contents']) == 1590,
         'Exact accepted ExistingPool restoration base')
    for row in base['destinations']:
        need(protected.get(row['path']) == row['sha256'], 'Every original restoration destination remains protected')
    for row in rows:
        add_protected(protected, {str(ROOT / relative(row['source'])): row['source_sha256'],
                                  str(ROOT / relative(row['object'])): row['object_sha256']})
    for record in descriptors.values():
        add_protected(protected, {str(D / relative(record['path'])): record['sha256']})
    for role, filename in (
            ('verification', 'native_cnf_verification.json'),
            ('canonical_summary', 'native_cnf_canonical_summary.json'),
            ('source_inventory', 'accepted_native_inventory.json'),
            ('custody_inventory', 'native_custody_inventory.json')):
        add_protected(protected, {str(D / 'accepted_dependencies' / filename): native[role]['sha256']})
    add_protected(protected, {str(D / 'source_api_review.json'): SOURCE_REVIEW_SHA,
                             str(D / 'accepted_dependencies/original_source_inventory.json'): target['source_inventory_sha256']})
    need(inputs['status'] == 'FROZEN_ACCEPTED_IMPORTS_ONLY' and inputs['module'] == MODULE and
         inputs['source_sha256'] == plan['source_sha256'] and inputs['source_bytes'] == 7758 and
         inputs['dependency_count'] == 89 and inputs['complete_closure_count'] == 90 and
         inputs['import_inventory_sha256'] == plan['inventory_sha256'] and
         inputs['requirements_sha256'] == plan['requirements_sha256'] and
         inputs['old_import_compiles'] == inputs['old_import_replays'] == 0 and
         inputs['new_target_compile_executed'] is False and
         inputs['actual_object'] is inputs['actual_compile_receipt'] is None,
         'Exact unexecuted new compile input boundary')
    actual = {}
    for row in inputs['protected_files']:
        need(row['path'] not in actual, 'No duplicate compile protection')
        add_protected(actual, {row['path']: row['sha256']})
    need(type(plan['protected_paths']) is int and len(actual) == plan['protected_paths'] == 2853 and
         actual == protected, 'Complete accepted map plus 21 exact source and evidence aliases')
    destinations = requirements['destinations']
    restored = {row['path']: row['sha256'] for row in destinations}
    need(requirements['status'] == 'BOUND_EXACT_ACCEPTED_EXISTING_POOL_AND_NATIVE_CNF_INPUTS' and
         len(restored) == len(destinations) == requirements['required_paths'] == 2853 and restored == actual and
         requirements['accepted_dependencies'] == 89 and requirements['target_closure'] == 90 and
         len(requirements['contents']) == requirements['distinct_payloads'] == plan['distinct_payloads'] == 1605 and
         requirements['new_target_object_in_inputs'] is False and
         requirements['new_runtime_destination'] == str(D / 'hosted_runtime') and
         destinations[:len(base['destinations'])] == base['destinations'] and
         all(canonical(requirements['contents'][key]) == canonical(value) for key, value in base['contents'].items()) and
         requirements['artifacts'] == base['artifacts'] and requirements['runtime'] == base['runtime'],
         'Every original restoration row, locator and runtime descriptor remains unchanged')
    for row in destinations:
        content = requirements['contents'][row['content_key']]
        need(row['sha256'] == row['content_key'] == content['sha256'] and
             type(row['bytes']) is int and row['bytes'] >= 0 and row['bytes'] == content['bytes'],
             'Exact restoration content size and digest')
    new_object = str(ROOT / 'anchored_successor_normalization/native/lean' /
                     Path(*MODULE.split('.')).with_suffix('.olean'))
    need(new_object not in actual and requirements['existing_pool_source_recompiles'] ==
         requirements['existing_pool_official_replays'] == requirements['existing_pool_original_intake_calls'] ==
         requirements['native_cnf_proof_replays'] == 0 and
         binding['existing_pool_source_recompiles'] == binding['existing_pool_official_replays'] ==
         binding['native_cnf_proof_replays'] == binding['original_intake_calls'] == binding['new_target_compile_calls'] == 0,
         'New target object absent and completed parent operations held')
    return {'status': 'PASS_ACTUAL_EXISTING_POOL_AND_NATIVE_CNF_BINDING',
            'accepted_dependency_modules': 89, 'complete_target_closure': 90,
            'protected_paths': len(actual), 'accepted_module_pins': pairs,
            'accepted_existing_pool_full_sha256': contract['full_acceptance_sha256'],
            'accepted_native_cnf_verification_sha256': native['verification']['sha256'],
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0,
            'existing_pool_source_recompiles': 0, 'existing_pool_official_replays': 0,
            'native_cnf_proof_replays': 0, 'original_intake_calls': 0}
