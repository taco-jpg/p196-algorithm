#!/usr/bin/env python3
"""Read only: require both actual accepted parent proofs before restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNativeWitness'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
BOUNDARY_SHA = 'ead79b69db1b7f9039f137b5685a2771321c86f7542bc68644630f96032844d8'
INVENTORY_SHA = 'e837cd53875d361edc99241c8883fe34af65525b8ecad83fc81f65e8fe0c3b92'
BASE_REQUIREMENTS_SHA = '6ad89469b17b0b9a27c58eb92f42844b327eb2cf48c35e5171f910c9c8e82108'
IMPORT_PINS_SHA = '5d7265b7eea0a895ef59868c2cba6a6f1cce544ba5ccddcc2d134d754e55b081'
SOURCE_REVIEW_SHA = 'e6f04b55fd0bbff4f705ac7ea3f9a40f26ae3ee26bc80a9f607bb6174f2db5dc'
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
    """Normalize only the two pinned original report schemas without rewriting them."""
    need(original['schema'] == contract['primary_schema'] and
         original['status'] == contract['primary_status'] and
         type(original['modules']) is list and len(original['modules']) == 1,
         'Exact accepted primary schema and original target')
    primary = dict(original)
    row = dict(original['modules'][0])
    if group == 'image':
        need(original['status'] == 'PASS' and
             acceptance['status'] == 'PASS_PROFILE_TRANSITION_IMAGE_ORIGINAL_FULL_ACCEPTANCE' and
             original['plan_sha256'] == acceptance['official_plan_sha256'] and
             original['wrapper_sha256'] == acceptance['wrapper_sha256'],
             'Genuine Image full acceptance with its original top-level plan and wrapper')
    else:
        need(group == 'compact' and original['status'] == row['status'] == 'FULL_KERNEL_PASS' and
             original['full_kernel_acceptance'] is True and original['source_recompile'] is False and
             original['incomplete_official_modules'] == [] and
             acceptance['status'] == 'PASS_PROFILE_COMPACT_TRANSITION_SEPARATOR_ORIGINAL_FULL_ACCEPTANCE',
             'Genuine Compact full acceptance after its preserved wrapper-only failure')
        need(type(original['complete_recovery_protected_key_count']) is int and
             original['complete_recovery_protected_key_count'] ==
             len(original['complete_recovery_protected_inputs']) == acceptance['recovery_protected_paths'] and
             original['original_official_protected_key_count'] ==
             len(original['protected_inputs']) == acceptance['original_official_protection_entries'],
             'Complete original Compact recovery and official protection maps')
        primary.update(status='PASS',
                       accepted_dependency_modules=original['accepted_import_module_count'],
                       accepted_dependency_compiles=original['old_import_compiles'],
                       accepted_dependency_replays=original['old_proof_replays'],
                       source_recompiles_during_official_gate=0, incomplete_modules=0,
                       protected_file_count=original['original_official_protected_key_count'],
                       plan_sha256=acceptance['original_plan_sha256'],
                       wrapper_sha256=acceptance['recovery_wrapper_sha256'],
                       additional_protected_inputs=original['complete_recovery_protected_inputs'])
        row['endpoints'] = [row['namespace'] + '.' + name for name in row['endpoints']]
        row['invocation_receipt_sha256'] = row['official_invocation_sha256']
    primary['modules'] = [row]
    return primary


def original_failed_compile_protections(package, plan):
    old_inputs = pinned_json(package, 'prior_failed_compile/original_execution_inputs.json',
                             '3036c10a0e86db41baa351983e173ba7ef029a68bce5cad573852c22c3cd7726')
    prior = pinned_json(package, 'prior_failed_compile/raw/compiler_stage_receipt.json',
                        '76798c862cf93f6bb300a7df15c8f8351c780a84f9e074449ff701ef2cf5e27f')
    manifest = pinned_json(package, 'prior_failed_compile/manifest.json',
                           'acf47aaddcbdb84964ae7ec17bad5864ec8b12cb87edb483e44f53e4d72f8b47')
    change = pinned_json(package, 'prior_failed_compile/source_derivation.json',
                         'df11b390561baab265221646d59b49f94000c1c33da589177d1ef8f29fbfd941')
    old_source = '15cca6f24d7ae5316a67ff2dc48471ba70b381642c5c321cd61069e0d1611428'
    new_source = '23318a871c807bf6007641caea49080e5530e27bf5fe15ff00919de3ec5e24f1'
    target = str(ROOT / 'anchored_successor_normalization/native/lean' /
                 Path(*MODULE.split('.')).with_suffix('.lean'))
    need(old_inputs['schema'] == 'p196-profile-compact-native-witness-execution-inputs-v1' and
         old_inputs['status'] == 'FROZEN_ACCEPTED_IMPORTS_ONLY' and old_inputs['module'] == MODULE and
         old_inputs['source_sha256'] == old_source and old_inputs['source_bytes'] == 4111 and
         old_inputs['dependency_count'] == 90 and old_inputs['complete_closure_count'] == 91 and
         old_inputs['old_import_compiles'] == old_inputs['old_import_replays'] == 0 and
         old_inputs['new_target_compile_executed'] is False and
         len(old_inputs['protected_files']) == 2807, 'Exact original failed-source input boundary')
    original = {}
    for row in old_inputs['protected_files']:
        need(row['path'] not in original and type(row['bytes']) is int and row['bytes'] >= 0,
             'Unique original input descriptor')
        add_protected(original, {row['path']: row['sha256']})
    expected_failure = dict(original)
    need(target not in original and target[:-5] + '.olean' not in original,
         'The target source and object were never original accepted imports')
    expected_failure[target] = old_source
    need(prior['schema'] == 'p196-owned-new-module-local-compile-v2' and
         prior['status'] == 'COMPILER_ERROR' and type(prior['returncode']) is int and prior['returncode'] == 1 and
         prior['module'] == MODULE and prior['source_sha256'] == old_source and
         prior['harness_sha256'] == 'dd99a13881b1d48c0751e956ab871d3b92dcdf04e9be2ec1f659649f66c768a3' and
         prior['compiler_sha256'] == COMPILER and prior['timeout_seconds'] == 60 and
         prior['virtual_memory_limit_bytes'] == 8589934592 and
         prior['official_replay'] is False and prior['old_import_build'] is False and
         prior['compiler_log_sha256'] == '6cf5bd896920d9b8f812cfdb29b92c15ab7a910a43999d2c8ec855d46b051517' and
         prior['protected_inputs_unchanged'] is True and
         canonical(prior['protected_inputs_before']) == canonical(prior['protected_inputs_after']) ==
         canonical(expected_failure) and len(expected_failure) == 2808 and
         'object_sha256' not in prior and 'object_bytes' not in prior,
         'Original unsuccessful compilation retained with every unchanged input and no accepted object')
    need(manifest['schema'] == 'p196-profile-compact-native-witness-original-first-compile-custody-v1' and
         manifest['status'] == 'ORIGINAL_RAW_CUSTODY_ONLY_NOT_PROOF_ACCEPTANCE' and
         manifest['source_commit'] == 'c86ac5e2ae59c251577b719d028f08e7eb75089a' and
         manifest['run_id'] == 51866189308 and manifest['job_id'] == 160352373152 and
         manifest['run_attempt'] == 1 and manifest['original_intake_closed'] is True and
         manifest['original_bodies_never_reserialized'] is True and
         manifest['additional_compiler_calls'] == manifest['additional_checker_calls'] ==
         manifest['additional_proof_calls'] == 0, 'Closed original failure custody; no acquisition is repeated')
    descriptors = plan['preserved_failed_compile_files']
    by_role = {entry['role']: entry for entry in descriptors}
    need(len(by_role) == len(descriptors) == 23 and
         len(manifest['exact_original_bodies']) == 19,
         'Exactly nineteen original bodies plus four fixed preservation aliases')
    expected_roles = set()
    for row in manifest['exact_original_bodies']:
        role = row['role']
        need(role not in expected_roles and role in by_role, 'Exact original failure role')
        expected_roles.add(role)
        entry = by_role[role]
        suffix = row['repository_path'].split('/original_first_compile_failure_51866189308/', 1)
        need(len(suffix) == 2 and entry['path'] == 'prior_failed_compile/' + suffix[1] and
             entry['sha256'] == row['sha256'] and entry['bytes'] == row['bytes'] and
             entry['git_blob'] == row['git_blob'], 'Exact original body identity and path')
    expected_roles.update({'custody_manifest', 'original_execution_inputs',
                           'source_derivation', 'canonical_original_runtime_READY'})
    need(set(by_role) == expected_roles, 'No unrelated preserved source')
    fixed = {
        'custody_manifest': ('prior_failed_compile/manifest.json',
                            'acf47aaddcbdb84964ae7ec17bad5864ec8b12cb87edb483e44f53e4d72f8b47'),
        'original_execution_inputs': ('prior_failed_compile/original_execution_inputs.json',
                                      '3036c10a0e86db41baa351983e173ba7ef029a68bce5cad573852c22c3cd7726'),
        'source_derivation': ('prior_failed_compile/source_derivation.json',
                              'df11b390561baab265221646d59b49f94000c1c33da589177d1ef8f29fbfd941'),
        'canonical_original_runtime_READY': ('prior_failed_compile/raw/native_runtime_ready.json',
                                             'ec77ca1c6fbf486941046c7fd14cbb1dc70cea4b27619a86c9c5c93e5ca1430c')}
    for role, (path, pin) in fixed.items():
        need(by_role[role]['path'] == path and by_role[role]['sha256'] == pin,
             'Exact fixed preservation alias')
    for entry in descriptors:
        read(package, {key: entry[key] for key in ('path', 'sha256', 'bytes')})
        expected_destination = (str(ROOT / 'profile_compact_native_witness/first_compile/hosted_runtime/NATIVE_RUNTIME_READY.json')
                                if entry['role'] == 'canonical_original_runtime_READY'
                                else str(ROOT / 'profile_compact_native_witness/compile_repair_0001' / entry['path']))
        need(entry['workspace_path'] == expected_destination and expected_destination != target,
             'Fresh preservation paths retain original READY without replacing the new source')
        add_protected(original, {expected_destination: entry['sha256']})
    old_snapshot = read(package, {key: by_role['compiler_stage_source_snapshot'][key]
                                  for key in ('path', 'sha256', 'bytes')})
    repaired = read(package, {'path': 'compile_source/ProfileCompactNativeWitness.lean.txt',
                              'sha256': new_source, 'bytes': 4137})
    old_binder, new_binder = '(∀ w : Word,', '(∀ w : Agent107.FoldedTransducer.Word,'
    need(digest(old_snapshot) == old_source and len(old_snapshot) == 4111 and
         old_snapshot.decode('utf-8').count(old_binder) == 1 and
         old_snapshot.decode('utf-8').replace(old_binder, new_binder) == repaired.decode('utf-8') and
         plan['source_sha256'] == new_source and plan['source_bytes'] == 4137,
         'The corrected type annotation is the sole Lean change')
    need(change['schema'] == 'p196-compact-native-witness-word-qualification-repair-v1' and
         change['parent_source_sha256'] == old_source and change['parent_source_bytes'] == 4111 and
         change['source_sha256'] == new_source and change['source_bytes'] == 4137 and
         change['operations'] == [{'from': old_binder, 'to': new_binder, 'count': 1}] and
         change['operation_count'] == change['replacement_count'] == 1 and
         change['forward_exact'] is True and change['inverse_exact'] is True and
         change['proof_statement_and_body_otherwise_byte_identical'] is True and
         change['compiler_calls'] == change['proof_calls'] == 0,
         'Reviewed one-literal source repair without a new proof claim')
    return original

def require_dependencies(package, plan):
    boundary = pinned_json(package, 'history/source_preparation/endpoint_plan.json', BOUNDARY_SHA)
    original = pinned_json(package, 'history/accepted_compact_compile/import_inventory.json', INVENTORY_SHA)
    source_inventory = pinned_json(package, 'history/source_preparation/import_inventory.json', IMPORT_PINS_SHA)
    need(type(source_inventory) is dict and
         source_inventory['schema'] == 'p196-compact-native-witness-accepted-import-inventory-v1' and
         source_inventory['status'] == 'SOURCE_ONLY_DERIVED_ACCEPTED_DEPENDENCIES' and
         source_inventory['module'] == MODULE and source_inventory['source_sha256'] == plan['source_sha256'] and
         type(source_inventory['source_bytes']) is int and source_inventory['source_bytes'] == 4137 and
         type(source_inventory['accepted_dependency_modules']) is int and source_inventory['accepted_dependency_modules'] == 90 and
         type(source_inventory['prospective_total_module_closure']) is int and source_inventory['prospective_total_module_closure'] == 91 and
         source_inventory['direct_imports'] ==
         ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage',
          'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator'] and
         type(source_inventory['modules']) is list and len(source_inventory['modules']) == 90 and
         source_inventory['source_compiles'] == source_inventory['import_replays'] == 0 and
         source_inventory['numeric_pending_imported'] is False and
         source_inventory['certificate_completeness_pending_imported'] is False and
         source_inventory['rank_exactness_imported'] is False and
         source_inventory['derivation']['compact_accepted_closure'] == 85 and
         source_inventory['derivation']['image_accepted_closure'] == 84 and
         source_inventory['derivation']['shared_modules'] == 79 and
         source_inventory['derivation']['actual_union'] == 90 and
         source_inventory['derivation']['all_common_source_object_edges_equal'] is True,
         'Exact source-derived accepted Image and Compact graph; no pending dependency')
    source_pins = source_inventory['modules']
    base = pinned_json(package, 'history/accepted_compact_official/requirements.json', BASE_REQUIREMENTS_SHA)
    source_review = pinned_json(package, 'compile_source/independent_source_API_review.json', SOURCE_REVIEW_SHA)
    binding = pinned_json(package, 'dependency_binding.json', plan['dependency_binding_sha256'])
    contracts = pinned_json(package, 'acceptance_contracts.json', plan['acceptance_contracts_sha256'])
    inventory = pinned_json(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    inputs = pinned_json(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    requirements = pinned_json(package, 'requirements.json', plan['requirements_sha256'])
    need(binding['status'] == contracts['status'] == 'BOUND_ACTUAL_IMAGE_COMPACT_ACCEPTANCE' and
         binding['module'] == contracts['module'] == MODULE and
         type(binding['dependency_count']) is int and binding['dependency_count'] == 90 and
         type(binding['complete_closure_count']) is int and binding['complete_closure_count'] == 91 and
         set(binding['groups']) == set(contracts['groups']) == {'image', 'compact'},
         'Both actual accepted parent proof groups must be bound')
    need(boundary['schema'] == 'p196-compact-native-witness-source-endpoint-plan-v1' and
         boundary['status'] == 'UNCOMPILED' and boundary['module'] == MODULE and
         boundary['accepted_dependency_modules'] == 90 and boundary['prospective_total_module_closure'] == 91 and
         boundary['source_sha256'] == plan['source_sha256'] == contracts['source_sha256'] and
         boundary['module_count'] == boundary['endpoint_count'] == 1 and
         type(boundary['endpoints']) is list and len(boundary['endpoints']) == 1 and
         boundary['endpoints'][0]['name'] == 'original_invariant_has_compact_native_witness' and
         boundary['endpoints'][0]['qualified_name'] == plan['endpoints'][0] and
         boundary['direct_imports'] == source_inventory['direct_imports'] and
         boundary['actual_accepted_proof'] is None,
         'Unchanged reviewed mathematical source boundary with its genuine endpoint-object schema')
    need(source_review['status'] == 'PASS_PROFILE_COMPACT_NATIVE_WITNESS_REPAIRED_SOURCE_API' and
         source_review['source_commit'] == contracts['source_boundary_commit'] ==
         'cf2cfed3dc457279019af4e2ea34dd945b4b2538' and
         source_review['source_sha256'] == plan['source_sha256'] and source_review['module'] == MODULE and
         source_review['source_bytes'] == 4137 and source_review['module_count'] == source_review['endpoint_count'] == 1 and
         source_review['endpoints'] == plan['endpoints'] and
         source_review['accepted_dependency_modules'] == source_review['accepted_import_module_count'] == 90 and
         source_review['prospective_total_module_closure'] == source_review['complete_target_closure'] == 91 and
         source_review['endpoint_plan_sha256'] == BOUNDARY_SHA and source_review['import_inventory_sha256'] == IMPORT_PINS_SHA and
         source_review['source_only'] is True and source_review['execution_authorized'] is False and
         source_review['compile_calls'] == source_review['checker_calls'] == source_review['proof_calls'] == 0 and
         contracts['source_API_review']['sha256'] == plan['source_api_review_sha256'] == SOURCE_REVIEW_SHA,
         'Actual independent source review without target verification')
    need(original['status'] == 'ORIGINAL_ACCEPTED_BASE_WITH_COMPLETED_SIBLING_RETAINED_AS_EVIDENCE' and
         original['module'] == contracts['groups']['compact']['module'] and
         original['source_sha256'] == contracts['groups']['compact']['source_sha256'] and
         original['accepted_dependency_modules'] == 84 and original['prospective_total_module_closure'] == 85 and
         type(source_pins) is list and len(source_pins) == 90,
         'Exact accepted Compact ancestor inventory and reviewed ninety-pair source boundary')
    reviewed_pairs = {row['module']: {'source': row['source_sha256'], 'object': row['object_sha256']}
                      for row in source_pins}
    need(len(reviewed_pairs) == 90, 'Unique reviewed source-pair inventory')
    need(inventory['status'] == 'BOUND_ACTUAL_ACCEPTED_DEPENDENCIES' and
         inventory['module'] == MODULE and inventory['source_sha256'] == boundary['source_sha256'] and
         inventory['direct_p196_imports'] == inventory['direct_imports'] ==
         ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage',
          'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator'] and
         type(inventory['accepted_dependency_modules']) is int and inventory['accepted_dependency_modules'] == 90 and
         type(inventory['prospective_total_module_closure']) is int and inventory['prospective_total_module_closure'] == 91 and
         inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,
         'Actual inventory is the exact union of both accepted parent closures')
    pairs, protected = {}, {}
    for group in ('image', 'compact'):
        desc, contract = binding['groups'][group], contracts['groups'][group]
        need(set(desc) == {'primary', 'official', 'invocation', 'compile', 'compiler_log',
                           'kernel_log', 'audit_log', 'audit_query', 'independent_review'},
             'Complete original proof evidence')
        raw = {key: read(package, value) for key, value in desc.items()}
        primary, official, invocation, compile_receipt = (
            json.loads(raw[key]) for key in ('primary', 'official', 'invocation', 'compile'))
        acceptance = json.loads(raw['independent_review'])
        primary = accepted_primary_view(group, primary, acceptance, contract)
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
    need(len(original_rows) == 84 and len(rows) == len(pairs) == 90 and
         set(rows) == set(pairs) == set(reviewed_pairs) and
         set(original_rows) < set(rows) and len(set(rows) - set(original_rows)) == 6 and
         all(contracts['groups'][group]['module'] in rows for group in ('image', 'compact')) and
         canonical(pairs) == canonical(reviewed_pairs),
         'Exactly the original Compact ancestor graph plus the six accepted union additions')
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
        add_protected(protected, {row['source']: row['source_sha256'], row['object']: row['object_sha256']})
    need(inputs['status'] == 'FROZEN_ACCEPTED_IMPORTS_ONLY' and inputs['module'] == MODULE and
         inputs['source_sha256'] == plan['source_sha256'] and
         type(inputs['dependency_count']) is int and inputs['dependency_count'] == 90 and
         type(inputs['complete_closure_count']) is int and inputs['complete_closure_count'] == 91 and
         inputs['import_inventory_sha256'] == plan['inventory_sha256'] and
         inputs['old_import_compiles'] == inputs['old_import_replays'] == 0 and
         inputs['new_target_compile_executed'] is False, 'Exact new compile input boundary')
    actual = {}
    for row in inputs['protected_files']:
        need(row['path'] not in actual, 'No duplicate compile protection path')
        add_protected(actual, {row['path']: row['sha256']})
    need(type(plan['protected_paths']) is int and plan['protected_paths'] == 2849 and
         len(actual) == plan['protected_paths'], 'Actual complete protected count')
    for row in base['destinations']:
        add_protected(protected, {row['path']: row['sha256']})
    for group, desc in binding['groups'].items():
        for key, record in desc.items():
            suffix = '.json' if key in {'primary', 'official', 'invocation', 'compile', 'independent_review'} else (
                '.lean.txt' if key == 'audit_query' else '.log')
            path = ROOT / 'profile_compact_native_witness/compile_repair_0001/actual_dependency_evidence' / group / (key + suffix)
            add_protected(protected, {str(path): record['sha256']})
    add_protected(protected, {str(ROOT / 'profile_compact_native_witness/compile_repair_0001/source_api_review.json'): SOURCE_REVIEW_SHA})
    add_protected(protected, original_failed_compile_protections(package, plan))
    need(canonical(actual) == canonical(protected),
         'Exact original accepted and actual-binding protection union')
    destinations = requirements['destinations']
    restored = {row['path']: row['sha256'] for row in destinations}
    need(len(restored) == len(destinations) == len(actual) and
         canonical(restored) == canonical(actual) and
         requirements['required_paths'] == plan['protected_paths'] and
         requirements['accepted_dependencies'] == 90 and requirements['target_closure'] == 91 and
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
    need(target_object not in actual, 'The new compact native witness object must not be supplied as an input')
    need(all(canonical(requirements['contents'][key]) == canonical(value) for key, value in base['contents'].items()),
         'Every original accepted content locator remains byte-exact')
    need(canonical(requirements['artifacts']) == canonical(base['artifacts']) and
         canonical(requirements['runtime']) == canonical(base['runtime']),
         'Original three artifact and runtime descriptors unchanged')
    return {'status': 'PASS_ACTUAL_IMAGE_COMPACT_BINDING',
            'accepted_dependency_modules': 90, 'complete_target_closure': 91,
            'protected_paths': len(actual), 'accepted_module_pins': pairs,
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0}
