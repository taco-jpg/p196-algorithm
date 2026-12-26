#!/usr/bin/env python3
"""Read only: bind the accepted CertificateCompleteness object before new restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_checked_numeric_characterization/first_compile'
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCheckedNumericCharacterization'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
BASE_INVENTORY_SHA = '327633be8f84907e24b487c998a5dbda7aed4201506f1de61f896a12dd1ed138'
BASE_REQUIREMENTS_SHA = '2c6560c3f86c7bc0cdc3d1685bacb9a1486f40a484277dd0cd75186a486c5514'
SOURCE_REVIEW_SHA = 'f7870ef9ed165f0be3ae7a18582df2ed3a0f688a66d2630f9ff70d25cd464f31'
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
    base_inventory = pinned_json(package, 'reference/accepted_stage0_inventory.json', BASE_INVENTORY_SHA)
    base = pinned_json(package, 'reference/accepted_stage0_requirements.json', BASE_REQUIREMENTS_SHA)
    source_review = pinned_json(package, 'history/independent_source_api_review.json', SOURCE_REVIEW_SHA)
    need(binding['schema'] == 'p196-checked-numeric-characterization-actual-parent-binding-v1' and
         binding['status'] == 'BOUND_ACTUAL_STAGE0_FULL_EVIDENCE_NO_EXECUTION' and
         binding['contracts_sha256'] == plan['acceptance_contracts_sha256'] and
         contracts['schema'] == 'p196-checked-numeric-characterization-actual-parent-contracts-v1' and
         contracts['status'] == 'ALL_87_DEPENDENCIES_ACTUALLY_ACCEPTED_TARGET_UNCOMPILED' and
         contracts['module'] == MODULE and contracts['source_sha256'] == plan['source_sha256'] and
         contracts['source_bytes'] == plan['source_bytes'] == 3644,
         'Exact current actual-parent contract')
    contract, target = contracts['stage0'], contracts['target']
    descriptors = binding['stage0']
    expected_roles = {'primary', 'full_acceptance', 'peer_review', 'official', 'invocation', 'compile',
                      'compiler_log', 'kernel_log', 'audit_log', 'audit_query', 'custody_manifest'}
    need(set(descriptors) == expected_roles, 'Exactly eleven retained parent-evidence roles')
    raw = {role: read(package, record) for role, record in descriptors.items()}
    records = {role: json.loads(raw[role]) for role in
               ('primary', 'full_acceptance', 'peer_review', 'official', 'invocation', 'compile', 'custody_manifest')}
    primary, full, peer, official, invocation, compiled = (
        records[role] for role in ('primary', 'full_acceptance', 'peer_review', 'official', 'invocation', 'compile'))
    name = contract['module']
    need(name == 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactCertificateCompleteness' and
         primary['schema'] == contract['primary_schema'] == 'p196-certificate-stage0-original-primary-verification-v1' and
         primary['status'] == contract['primary_status'] == 'PASS_FIRST_SAME_OBJECT_OFFICIAL_EVIDENCE_PENDING_INDEPENDENT_REVIEW' and
         full['schema'] == contract['full_acceptance_schema'] == 'p196-numeric-certificate-stage0-root-full-acceptance-v1' and
         full['status'] == contract['full_acceptance_status'] == 'PASS_NUMERIC_CERTIFICATE_STAGE0_ORIGINAL_FULL_ACCEPTANCE' and
         peer['schema'] == contract['peer_schema'] == 'p196-numeric-certificate-stage0-independent-original-full-review-v1' and
         peer['status'] == contract['peer_status'] == 'PASS_NUMERIC_CERTIFICATE_STAGE0_ORIGINAL_FULL_VERIFICATION' and
         peer['all_checks_pass'] is True and full['full_kernel_acceptance'] is True and
         peer['full_kernel_acceptance'] is True and
         full['complete_modules'] == ['ProfileCompactCertificateCompleteness'] and
         full['incomplete_modules'] == [] and full['stage1_acceptance'] is False,
         'Distinct original primary, independent peer and final Root FULL schema')
    for key in ('module', 'source_commit', 'run_id', 'job_id', 'attempt', 'source_git_blob', 'source_sha256',
                'source_bytes', 'object_git_blob', 'object_sha256', 'object_bytes', 'endpoints',
                'ordered_axiom_audit', 'kernel_replay', 'axiom_audit', 'accepted_dependency_modules',
                'closure_modules', 'protected_raw_entries', 'protected_normalized_paths',
                'original_strict_acceptance_commit', 'original_strict_acceptance_sha256'):
        need(canonical(primary[key]) == canonical(full[key]), 'Root adoption preserves original field: ' + key)
    need(primary['source_commit'] == contract['source_commit'] == '88a3f731276c8836b8b375290a96bef7b840695c' and
         primary['run_id'] == contract['run_id'] == peer['original_run_id'] == 51882710531 and
         primary['job_id'] == contract['job_id'] == peer['original_job_id'] == 160405600075 and
         type(primary['attempt']) is int and primary['attempt'] == contract['attempt'] == peer['original_attempt'] == 1,
         'Exact already completed original stage0 run')
    for key in ('source_sha256', 'source_bytes', 'source_git_blob', 'object_sha256', 'object_bytes', 'object_git_blob'):
        need(full[key] == contract[key], 'Accepted unchanged original source/object identity: ' + key)
    need(full['primary_sha256'] == digest(raw['primary']) == contract['primary_sha256'] and
         full['independent_review_sha256'] == digest(raw['peer_review']) == contract['independent_peer_sha256'] and
         digest(raw['full_acceptance']) == contract['full_acceptance_sha256'] and
         full['custody_manifest_sha256'] == digest(raw['custody_manifest']) == contract['custody_manifest_sha256'] and
         full['official_receipt']['sha256'] == digest(raw['official']) == peer['official_receipt']['sha256'] and
         full['official_invocation']['sha256'] == digest(raw['invocation']) == peer['invocation']['sha256'],
         'Every original evidence byte is bound by accepted FULL and peer records')
    need(full['module_count'] == 1 and full['endpoint_count'] == contract['endpoint_count'] == 3 and
         full['accepted_dependency_modules'] == contract['accepted_dependencies'] == 86 and
         full['closure_modules'] == full['target_closure'] == contract['closure'] == 87 and
         full['protected_raw_entries'] == peer['official_protection_entries'] == 2920 and
         full['protected_normalized_paths'] == peer['normalized_protection_paths'] == 2748 and
         full['same_object_official_replays'] == peer['same_object_official_replays'] == 1 and
         full['fresh_endpoint_audits'] == peer['fresh_endpoint_audits'] == 3 and
         full['actual_official_helper_calls'] == peer['actual_official_helper_calls'] == 1 and
         full['source_recompile'] is False and peer['source_recompile'] is False and
         full['new_target_compilations'] == full['old_import_compiles'] == full['old_proof_replays'] == 0 and
         full['stage1_started'] is False and peer['stage1_started'] is False and
         full['original_intake_closed'] is True and peer['original_intake_closed'] is True,
         'Completed stage0 proof only; no repeated old operation')
    need(official['status'] == invocation['status'] == 'PASS' and official['module'] == invocation['module'] == name and
         official['compiler_sha256'] == full['compiler_sha256'] == contract['compiler_sha256'] == COMPILER and
         official['checker_sha256'] == full['checker_sha256'] == contract['checker_sha256'] == CHECKER and
         invocation['helper_sha256'] == contract['helper_sha256'] == HELPER and
         invocation['plan_sha256'] == contract['actual_plan_sha256'] == peer['actual_plan']['sha256'] and
         invocation['wrapper_sha256'] == contract['actual_wrapper_sha256'] == peer['actual_wrapper']['sha256'] and
         invocation['official_receipt_sha256'] == digest(raw['official']) and
         official['source_recompile'] is False and invocation['source_recompile'] is False and
         invocation['accepted_import_replays'] == 0 and invocation['official_replays'] == 1 and
         invocation['fresh_endpoint_audits'] == 3 and
         official['address_space_limit_bytes'] == 8589934592 and official['timeout_per_step'] == 1200,
         'Exact original same-object kernel receipt and invocation')
    need(official['before'] == official['after'] == invocation['expected_closure'] and
         len(official['before']) == 87 and official['before'][name] ==
         {'source': contract['source_sha256'], 'object': contract['object_sha256']} and
         invocation['protected_before'] == invocation['protected_after'] and
         len(invocation['protected_before']) == 2920,
         'Complete original closure and all original raw protection keys')
    endpoints = contract['endpoints']
    need(official['endpoints'] == full['endpoints'] == peer['qualified_endpoints'] == endpoints and len(endpoints) == 3,
         'Exact ordered completed stage0 endpoints')
    audited = audit(raw['audit_log'], endpoints)
    need(audited == invocation['ordered_axiom_audit'] == full['ordered_axiom_audit'] and
         raw['audit_query'] == ('import ' + name + '\n' +
                               ''.join('#print axioms ' + item + '\n' for item in endpoints)).encode() and
         raw['kernel_log'] == ('replaying ' + name + '\n').encode(),
         'Original imported query, audit text and kernel log')
    steps = official['steps']
    need(len(steps) == 2 and steps[0] == full['kernel_replay'] and steps[1] == full['axiom_audit'] and
         steps[0]['stage'] == 'official_kernel_replay' and steps[1]['stage'] == 'imported_axiom_audit' and
         all(type(step['returncode']) is int and step['returncode'] == 0 for step in steps) and
         steps[0]['log_sha256'] == digest(raw['kernel_log']) and
         steps[1]['log_sha256'] == digest(raw['audit_log']),
         'Both original successful commands and their unchanged logs')
    lean = ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean'
    checker = ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'
    need(steps[0]['command'] == [str(checker), '--verbose', name] and
         steps[1]['command'] == [str(lean), '-j1', '-s65536', '-DwarningAsError=true',
          str(ROOT / 'profile_numeric_certificate_chain/stage0_official_recovery_0001/official_gate/transport_kernel_verification/ProfileCompactCertificateCompleteness/attempt_0001/AxiomAudit.lean')],
         'Exact previously completed checker and imported audit commands')
    target_source = ROOT / 'anchored_successor_normalization/native/lean' / Path(*name.split('.')).with_suffix('.lean')
    compiled_stage = Path('/tmp/p196_profile_numeric_certificate_chain_repair1_00_ProfileCompactCertificateCompleteness/ProfileCompactCertificateCompleteness/attempt_0001')
    need(compiled['schema'] == 'p196-owned-new-module-local-compile-v2' and
         compiled['status'] == 'COMPILER_SUCCESS' and type(compiled['returncode']) is int and compiled['returncode'] == 0 and
         compiled['module'] == name and compiled['source_sha256'] == contract['source_sha256'] and
         compiled['object_sha256'] == contract['object_sha256'] and compiled['object_bytes'] == contract['object_bytes'] and
         compiled['compiler_sha256'] == COMPILER and compiled['official_replay'] is False and compiled['old_import_build'] is False and
         compiled['timeout_seconds'] == 60 and compiled['virtual_memory_limit_bytes'] == 8589934592 and
         compiled['command'] == [str(lean), '-j1', '-s262144', '-DwarningAsError=true', '-o',
                                 str(compiled_stage / 'module.olean'), str(target_source)] and
         compiled['protected_inputs_before'] == compiled['protected_inputs_after'] and
         compiled['protected_inputs_unchanged'] is True and len(compiled['protected_inputs_before']) == 2513 and
         compiled['compiler_log_sha256'] == digest(raw['compiler_log']) and
         digest(raw['compile']) == peer['original_compile_receipt']['sha256'] and
         audit(raw['compiler_log'], endpoints) == audited,
         'Genuine original strict compile is preserved, never invoked')
    source_peer = contracts['target']
    need(source_review['status'] == source_peer['source_api_status'] == 'PASS_CHECKED_NUMERIC_CHARACTERIZATION_SOURCE_API' and
         source_review['reviewed_commit'] == plan['compile_preparation_commit'] ==
         '9e8c5f519d06b31b433553d9dcf8b81b3063a5be' and
         source_review['source_sha256'] == plan['source_sha256'] and source_review['source_bytes'] == 3644 and
         source_review['module'] == MODULE and source_review['module_count'] == source_review['endpoint_count'] == 1 and
         source_review['endpoints'] == source_peer['endpoints'] == plan['endpoints'] and
         source_review['execution_authorized'] is False and source_review['actual_object'] is None,
         'Historical source/API review remains exact; current dependency adoption is separate')
    old_source = (package / 'history/accepted_target_source/reference/ProfileCompactCertificateCompleteness.lean').read_bytes()
    accepted_source = (package / 'reference/accepted_stage0_source.lean').read_bytes()
    adoption = contracts['historical_source_api_adoption']
    old, new = adoption['literal_old'].encode(), adoption['literal_new'].encode()
    need(digest(old_source) == source_review['direct_import_source_sha256'] == adoption['historical_stage0_source_sha256'] and
         digest(accepted_source) == contract['source_sha256'] == adoption['actual_stage0_source_sha256'] and
         old_source.count(old) == 1 and old_source.replace(old, new) == accepted_source and
         old == b'(candidate_onehot : candidate.OneHot)' and new == b'(_candidate_onehot : candidate.OneHot)' and
         source_review['numeric_source_sha256'] == adoption['old_pending_numeric_source_sha256'] ==
         adoption['current_numeric_source_sha256'],
         'The accepted linter repair changes only the unused nested binder name')
    rows = inventory['modules']
    by_name = {row['module']: row for row in rows}
    need(inventory['module'] == MODULE and inventory['source_sha256'] == plan['source_sha256'] and
         inventory['source_bytes'] == 3644 and len(rows) == len(by_name) == 87 and
         inventory['accepted_dependency_modules'] == 87 and inventory['prospective_total_module_closure'] == 88 and
         inventory['direct_p196_imports'] == inventory['direct_imports'] == [name] and
         len(base_inventory['modules']) == base_inventory['accepted_dependency_modules'] == 86 and
         base_inventory['prospective_total_module_closure'] == 87 and
         all(canonical(by_name[row['module']]) == canonical(row) for row in base_inventory['modules']),
         'Every accepted base import row is unchanged, with one accepted stage0 module added')
    parent = by_name[name]
    need(parent['source_sha256'] == contract['source_sha256'] and parent['source_bytes'] == contract['source_bytes'] and
         parent['object_sha256'] == contract['object_sha256'] and parent['object_bytes'] == contract['object_bytes'] and
         parent['source_git_blob'] == contract['source_git_blob'] and
         parent['source'] == str(target_source.relative_to(ROOT)) and
         parent['object'] == str(target_source.with_suffix('.olean').relative_to(ROOT)) and
         parent['direct_p196_imports'] == base_inventory['direct_p196_imports'],
         'The exact accepted stage0 source/object pair extends the old import inventory')
    reached, pending = set(), [name]
    while pending:
        current = pending.pop()
        if current in reached:
            continue
        need(current in by_name and current != MODULE, 'Every transitive dependency is already accepted')
        reached.add(current)
        pending.extend(by_name[current]['direct_p196_imports'])
    pairs = {row['module']: {'source': row['source_sha256'], 'object': row['object_sha256']} for row in rows}
    need(reached == set(by_name) and pairs == official['before'], 'Exact 87-node accepted dependency graph')
    protected = {}
    add_protected(protected, invocation['protected_before'])
    need(len(protected) == 2748, 'All 2920 original spellings normalize without a conflict')
    for path, pin in compiled['protected_inputs_before'].items():
        need(protected.get(path) == pin, 'Every original compile protection remains exact')
    for row in rows:
        need(protected.get(str(ROOT / relative(row['source']))) == row['source_sha256'] and
             protected.get(str(ROOT / relative(row['object']))) == row['object_sha256'],
             'Every accepted source/object pair remains protected')
    need(base['required_paths'] == len(base['destinations']) == 2535 and
         base['distinct_payloads'] == len(base['contents']) == 1519,
         'Exact original restoration base')
    for row in base['destinations']:
        need(protected.get(row['path']) == row['sha256'], 'Every original restoration destination remains protected')
    for record in descriptors.values():
        add_protected(protected, {str(D / relative(record['path'])): record['sha256']})
    add_protected(protected, {str(D / 'source_api_review.json'): SOURCE_REVIEW_SHA})
    need(inputs['status'] == 'FROZEN_ACCEPTED_IMPORTS_ONLY' and inputs['module'] == MODULE and
         inputs['source_sha256'] == plan['source_sha256'] and inputs['dependency_count'] == 87 and
         inputs['complete_closure_count'] == 88 and inputs['import_inventory_sha256'] == plan['inventory_sha256'] and
         inputs['requirements_sha256'] == plan['requirements_sha256'] and
         inputs['old_import_compiles'] == inputs['old_import_replays'] == 0 and
         inputs['new_target_compile_executed'] is False, 'Exact new compile input boundary')
    actual = {}
    for row in inputs['protected_files']:
        need(row['path'] not in actual, 'No duplicate compile protection')
        add_protected(actual, {row['path']: row['sha256']})
    need(type(plan['protected_paths']) is int and len(actual) == plan['protected_paths'] == 2760 and
         actual == protected, 'Exact complete accepted map plus twelve new evidence aliases')
    destinations = requirements['destinations']
    restored = {row['path']: row['sha256'] for row in destinations}
    need(len(restored) == len(destinations) == requirements['required_paths'] == 2760 and restored == actual and
         requirements['accepted_dependencies'] == 87 and requirements['target_closure'] == 88 and
         len(requirements['contents']) == requirements['distinct_payloads'] == plan['distinct_payloads'] == 1564 and
         requirements['new_target_object_in_inputs'] is False and
         requirements['new_runtime_destination'] == str(D / 'hosted_runtime') and
         all(row in destinations for row in base['destinations']) and
         all(canonical(requirements['contents'][key]) == canonical(value) for key, value in base['contents'].items()) and
         requirements['artifacts'] == base['artifacts'] and requirements['runtime'] == base['runtime'],
         'Complete restoration map, original locators and runtime descriptors remain unchanged')
    for row in destinations:
        content = requirements['contents'][row['content_key']]
        need(row['sha256'] == row['content_key'] == content['sha256'] and
             type(row['bytes']) is int and row['bytes'] >= 0 and row['bytes'] == content['bytes'],
             'Exact restoration content size and digest')
    new_object = str(ROOT / 'anchored_successor_normalization/native/lean' /
                     Path(*MODULE.split('.')).with_suffix('.olean'))
    need(new_object not in actual and requirements['stage0_source_recompiles'] ==
         requirements['stage0_official_replays'] == requirements['stage0_original_intake_calls'] == 0,
         'New target object absent and all completed stage0 operations held')
    return {'status': 'PASS_ACTUAL_CERTIFICATE_STAGE0_FULL_BINDING',
            'accepted_dependency_modules': 87, 'complete_target_closure': 88,
            'protected_paths': len(actual), 'accepted_module_pins': pairs,
            'accepted_stage0_full_sha256': contract['full_acceptance_sha256'],
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0,
            'stage0_source_recompiles': 0, 'stage0_official_replays': 0, 'original_intake_calls': 0}
