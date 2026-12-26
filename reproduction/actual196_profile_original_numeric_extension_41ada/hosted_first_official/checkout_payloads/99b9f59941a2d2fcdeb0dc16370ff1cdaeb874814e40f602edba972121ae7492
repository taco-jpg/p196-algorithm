#!/usr/bin/env python3
"""Read only: require both actual accepted parent proofs before restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileOriginalNumericExtension'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
BOUNDARY_SHA = '7ffd1f1c8cc1513fa8eb4f37a7716803e3193efa4f6b13f72bfc024fd2f9802b'
INVENTORY_SHA = '9df58ba89ab1acebc3c1ff68bde5739ea4dab6772479948c6624ef10703fe2ce'
BASE_REQUIREMENTS_SHA = 'bef89bb1a824017e7eaa1288923fecef9989e1f4bfba72fa03f7d8d7f0e11d51'
IMPORT_PINS_SHA = '2aafae1d57cd485bc4608d50c9d4fb0196af6096602edf06751947eae1c50a51'
SOURCE_REVIEW_SHA = '0c3a26e56b187638cb911b01b201b4a45b5ae976f5f98123fe1d2f0f12d63881'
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

def accepted_primary_view(group, original, acceptance, invocation, contract):
    """Read-only views of two pinned original schemas; preserve all original bytes."""
    need(original['schema'] == contract['primary_schema'] and
         original['status'] == contract['primary_status'] and
         acceptance['schema'] == contract['independent_review_schema'] and
         acceptance['status'] == contract['independent_review_status'] and
         type(original['modules']) is list and len(original['modules']) == 1 and
         type(original['incomplete_modules']) is list and original['incomplete_modules'] == [],
         'Exact original accepted schemas and no incomplete modules')
    primary, accepted = dict(original), dict(acceptance)
    row = dict(original['modules'][0])
    primary['incomplete_modules'] = 0
    if group == 'native':
        need(original['status'] == 'PASS_ROOT_ACTUAL_FIRST_OFFICIAL_ONE_MODULE_ONE_ENDPOINT' and
             acceptance['status'] == 'FULL_KERNEL_PASS_ONE_MODULE_ONE_ENDPOINT' and
             acceptance['root_final_adoption'] is True and
             acceptance['independent_actual_result_acceptance'] is True and
             acceptance['source_compiles_during_official_gate'] ==
             acceptance['old_import_compiles'] == acceptance['old_import_replays'] == 0 and
             acceptance['fresh_kernel_replays'] == acceptance['fresh_imported_endpoint_audits'] == 1 and
             original['raw_official_protection_keys'] == acceptance['raw_protection_keys'] ==
             len(invocation['protected_before']) == contract['protected_original_keys'] and
             original['plan_sha256'] == acceptance['official_plan_sha256'] and
             original['wrapper_sha256'] == acceptance['wrapper_sha256'] and
             canonical(original['complete_closure']) == canonical(invocation['expected_closure']),
             'Genuine NativeWitness FULL adoption and exact original protection map')
        primary.update(status='PASS', protected_file_count=original['raw_official_protection_keys'],
                       protected_inputs=invocation['protected_before'])
        row['endpoints'] = [row['namespace'] + '.' + name for name in row['endpoints']]
        row['official_receipt_sha256'] = original['official_receipt']['sha256']
        row['invocation_receipt_sha256'] = original['invocation']['sha256']
        row['ordered_axiom_audit'] = original['fresh_ordered_axioms']
        accepted.update(primary_sha256=acceptance['primary']['sha256'],
                        source_sha256=acceptance['source']['sha256'],
                        object_sha256=acceptance['object']['sha256'],
                        official_receipt_sha256=acceptance['official_receipt']['sha256'],
                        invocation_receipt_sha256=acceptance['invocation']['sha256'])
        need(row['endpoints'] == acceptance['endpoints'] and
             row['object_bytes'] == acceptance['object']['bytes'] and
             canonical(row['ordered_axiom_audit']) == canonical(acceptance['ordered_axioms']),
             'NativeWitness adopted endpoint and original object')
    else:
        need(group == 'numeric' and original['status'] == 'PASS' and
             acceptance['status'] == 'PASS_PROFILE_COMPACT_NUMERIC_CLAUSE_ORIGINAL_FULL_ACCEPTANCE' and
             acceptance['all_checks_pass'] is True and
             acceptance['module']['module'] == row['module'] and
             acceptance['official_protected_entries'] == original['protected_file_count'] ==
             len(original['protected_inputs']) == contract['protected_original_keys'] and
             acceptance['source_recompiles'] == acceptance['accepted_import_replays'] == 0,
             'Genuine repaired Numeric FULL adoption with the actual empty-list schema')
        for key in ('source_sha256', 'object_sha256', 'official_receipt_sha256',
                    'invocation_receipt_sha256'):
            accepted[key] = acceptance['module'][key]
        need(acceptance['module']['endpoints'] == row['endpoints'] and
             acceptance['module']['object_bytes'] == row['object_bytes'] and
             canonical(acceptance['module']['ordered_axiom_audit']) == canonical(row['ordered_axiom_audit']),
             'Numeric adopted endpoint order and original object')
    primary['modules'] = [row]
    return primary, accepted

def require_dependencies(package, plan):
    boundary = pinned_json(package, 'history/source_preparation/endpoint_plan.json', BOUNDARY_SHA)
    original = pinned_json(package, 'history/accepted_native_compile/import_inventory.json', INVENTORY_SHA)
    source_inventory = pinned_json(package, 'binding/accepted_import_union.json', IMPORT_PINS_SHA)
    need(type(source_inventory) is dict and
         source_inventory['schema'] == 'p196-original-numeric-extension-bound-source-import-union-v1' and
         source_inventory['status'] == 'ACTUAL_ACCEPTED_NATIVE_NUMERIC_UNION' and
         source_inventory['module'] == MODULE and source_inventory['source_sha256'] == plan['source_sha256'] and
         type(source_inventory['source_bytes']) is int and source_inventory['source_bytes'] == 6994 and
         type(source_inventory['accepted_dependency_modules']) is int and source_inventory['accepted_dependency_modules'] == 92 and
         type(source_inventory['prospective_total_module_closure']) is int and source_inventory['prospective_total_module_closure'] == 93 and
         source_inventory['direct_imports'] ==
         ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNativeWitness',
          'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause'] and
         type(source_inventory['modules']) is list and len(source_inventory['modules']) == 92 and
         source_inventory['source_compiles'] == source_inventory['import_replays'] == 0 and
         source_inventory['pending_dependencies'] == 0 and
         source_inventory['derivation']['native_accepted_closure'] == 91 and
         source_inventory['derivation']['numeric_accepted_closure'] == 86 and
         source_inventory['derivation']['shared_modules'] == 85 and
         source_inventory['derivation']['actual_union'] == 92 and
         source_inventory['derivation']['all_common_source_object_edges_equal'] is True and
         source_inventory['derivation']['all_rows_reachable_from_exact_direct_imports'] is True,
         'Exact actual NativeWitness and Numeric accepted graph; no pending dependency')
    source_pins = source_inventory['modules']
    base = pinned_json(package, 'history/accepted_native_official/requirements.json', BASE_REQUIREMENTS_SHA)
    source_review = pinned_json(package, 'compile_source/independent_source_API_review.json', SOURCE_REVIEW_SHA)
    binding = pinned_json(package, 'dependency_binding.json', plan['dependency_binding_sha256'])
    contracts = pinned_json(package, 'acceptance_contracts.json', plan['acceptance_contracts_sha256'])
    inventory = pinned_json(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    inputs = pinned_json(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    requirements = pinned_json(package, 'requirements.json', plan['requirements_sha256'])
    need(binding['status'] == contracts['status'] == 'BOUND_ACTUAL_NATIVE_NUMERIC_ACCEPTANCE' and
         binding['module'] == contracts['module'] == MODULE and
         type(binding['dependency_count']) is int and binding['dependency_count'] == 92 and
         type(binding['complete_closure_count']) is int and binding['complete_closure_count'] == 93 and
         set(binding['groups']) == set(contracts['groups']) == {'native', 'numeric'},
         'Both actual accepted parent proof groups must be bound')
    need(boundary['schema'] == 'p196-original-numeric-extension-endpoint-plan-v1' and
         boundary['status'] == 'UNCOMPILED_NAMESPACE_REPAIR_SOURCE_REVIEW_PENDING' and
         boundary['module'] == MODULE and
         boundary['accepted_dependency_modules_currently'] == 91 and
         boundary['prospective_dependency_modules'] == 92 and boundary['prospective_total_module_closure'] == 93 and
         boundary['source_sha256'] == plan['source_sha256'] == contracts['source_sha256'] and
         boundary['source_bytes'] == 6994 and boundary['module_count'] == boundary['endpoint_count'] == 1 and
         type(boundary['endpoints']) is list and len(boundary['endpoints']) == 1 and
         boundary['endpoints'][0]['name'] == 'original_invariant_has_checked_numeric_extension' and
         boundary['endpoints'][0]['qualified_name'] == plan['endpoints'][0] and
         boundary['direct_imports'] == source_inventory['direct_imports'],
         'Unchanged namespace-repaired source boundary; historical pending fields stay original')
    need(source_review['status'] == 'PASS_PROFILE_ORIGINAL_NUMERIC_EXTENSION_NAMESPACE_REPAIR_SOURCE_API' and
         source_review['source_commit'] == contracts['source_boundary_commit'] ==
         '4f0994a8811ba92e52454a2e98606c1454be69e6' and
         source_review['source_sha256'] == plan['source_sha256'] and source_review['module'] == MODULE and
         source_review['source_bytes'] == 6994 and source_review['module_count'] == source_review['endpoint_count'] == 1 and
         source_review['endpoints'] == plan['endpoints'] and
         source_review['accepted_dependency_modules_currently'] == 91 and
         source_review['prospective_dependency_modules'] == 92 and source_review['prospective_total_module_closure'] == 93 and
         source_review['endpoint_plan_sha256'] == BOUNDARY_SHA and
         source_review['source_only'] is True and source_review['execution_authorized'] is False and
         source_review['compile_calls'] == source_review['checker_calls'] == source_review['proof_calls'] == 0 and
         contracts['source_API_review']['sha256'] == plan['source_api_review_sha256'] == SOURCE_REVIEW_SHA and
         len(source_review['pending_actual_dependencies']) == 1 and
         source_review['pending_actual_dependencies'][0]['module'] == contracts['groups']['native']['module'] and
         source_review['pending_actual_dependencies'][0]['expected_source_sha256'] ==
         contracts['groups']['native']['source_sha256'] and
         source_review['pending_actual_dependencies'][0]['actual_object'] is None and
         source_review['pending_actual_dependencies'][0]['actual_full_acceptance'] is None and
         source_review['numeric_full_acceptance']['sha256'] ==
         contracts['groups']['numeric']['independent_review_sha256'],
         'Historical independent source review plus separately bound genuine current acceptance')
    need(original['status'] == 'BOUND_ACTUAL_ACCEPTED_DEPENDENCIES' and
         original['module'] == contracts['groups']['native']['module'] and
         original['source_sha256'] == contracts['groups']['native']['source_sha256'] and
         original['source_bytes'] == 4137 and
         original['accepted_dependency_modules'] == 90 and original['prospective_total_module_closure'] == 91 and
         type(source_pins) is list and len(source_pins) == 92,
         'Exact original accepted NativeWitness ninety-row compile inventory')
    reviewed_pairs = {row['module']: {'source': row['source_sha256'], 'object': row['object_sha256']}
                      for row in source_pins}
    need(len(reviewed_pairs) == 92, 'Unique actual source-pair inventory')
    need(inventory['status'] == 'BOUND_ACTUAL_ACCEPTED_DEPENDENCIES' and
         inventory['module'] == MODULE and inventory['source_sha256'] == boundary['source_sha256'] and
         inventory['source_bytes'] == 6994 and
         inventory['direct_p196_imports'] == inventory['direct_imports'] ==
         ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNativeWitness',
          'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause'] and
         type(inventory['accepted_dependency_modules']) is int and inventory['accepted_dependency_modules'] == 92 and
         type(inventory['prospective_total_module_closure']) is int and inventory['prospective_total_module_closure'] == 93 and
         inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,
         'Actual inventory is the exact union of both accepted parent closures')
    pairs, protected = {}, {}
    for group in ('native', 'numeric'):
        desc, contract = binding['groups'][group], contracts['groups'][group]
        need(set(desc) == {'primary', 'official', 'invocation', 'compile', 'compiler_log',
                           'kernel_log', 'audit_log', 'audit_query', 'independent_review'},
             'Complete original proof evidence')
        raw = {key: read(package, value) for key, value in desc.items()}
        primary, official, invocation, compile_receipt = (
            json.loads(raw[key]) for key in ('primary', 'official', 'invocation', 'compile'))
        acceptance = json.loads(raw['independent_review'])
        primary, acceptance = accepted_primary_view(group, primary, acceptance, invocation, contract)
        need(type(contract['primary_sha256']) is str and
             re.fullmatch('[0-9a-f]{64}', contract['primary_sha256']) is not None and
             desc['primary']['sha256'] == contract['primary_sha256'] and
             desc['independent_review']['sha256'] == contract['independent_review_sha256'] and
             type(acceptance['status']) is str and acceptance['status'] == contract['independent_review_status'] and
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
    need(len(original_rows) == 90 and len(rows) == len(pairs) == 92 and
         set(rows) == set(pairs) == set(reviewed_pairs) and
         set(original_rows) < set(rows) and len(set(rows) - set(original_rows)) == 2 and
         all(contracts['groups'][group]['module'] in rows for group in ('native', 'numeric')) and
         canonical(pairs) == canonical(reviewed_pairs),
         'Exactly the original NativeWitness ancestor graph plus the two accepted direct parents')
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
         type(inputs['dependency_count']) is int and inputs['dependency_count'] == 92 and
         type(inputs['complete_closure_count']) is int and inputs['complete_closure_count'] == 93 and
         inputs['import_inventory_sha256'] == plan['inventory_sha256'] and
         inputs['old_import_compiles'] == inputs['old_import_replays'] == 0 and
         inputs['new_target_compile_executed'] is False, 'Exact new compile input boundary')
    actual = {}
    for row in inputs['protected_files']:
        need(row['path'] not in actual, 'No duplicate compile protection path')
        add_protected(actual, {row['path']: row['sha256']})
    need(type(plan['protected_paths']) is int and plan['protected_paths'] == 3968 and
         len(actual) == plan['protected_paths'], 'Actual complete protected count')
    for row in base['destinations']:
        add_protected(protected, {row['path']: row['sha256']})
    for group, desc in binding['groups'].items():
        for key, record in desc.items():
            suffix = '.json' if key in {'primary', 'official', 'invocation', 'compile', 'independent_review'} else (
                '.lean.txt' if key == 'audit_query' else '.log')
            path = ROOT / 'profile_original_numeric_extension/first_compile/actual_dependency_evidence' / group / (key + suffix)
            add_protected(protected, {str(path): record['sha256']})
    add_protected(protected, {str(ROOT / 'profile_original_numeric_extension/first_compile/source_api_review.json'): SOURCE_REVIEW_SHA})
    add_protected(protected, {str(ROOT / 'profile_original_numeric_extension/checkout_repair1_compile/source_api_review.json'): SOURCE_REVIEW_SHA})
    need(canonical(actual) == canonical(protected),
         'Exact original accepted and actual-binding protection union')
    destinations = requirements['destinations']
    restored = {row['path']: row['sha256'] for row in destinations}
    need(len(restored) == len(destinations) == len(actual) and
         canonical(restored) == canonical(actual) and
         requirements['required_paths'] == plan['protected_paths'] and
         requirements['accepted_dependencies'] == 92 and requirements['target_closure'] == 93 and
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
    need(target_object not in actual, 'The new original numeric extension object must not be supplied as an input')
    need(all(canonical(requirements['contents'][key]) == canonical(value) for key, value in base['contents'].items()),
         'Every original accepted content locator remains byte-exact')
    need(canonical(requirements['artifacts']) == canonical(base['artifacts']) and
         canonical(requirements['runtime']) == canonical(base['runtime']),
         'Original three artifact and runtime descriptors unchanged')
    return {'status': 'PASS_ACTUAL_NATIVE_NUMERIC_BINDING',
            'accepted_dependency_modules': 92, 'complete_target_closure': 93,
            'protected_paths': len(actual), 'accepted_module_pins': pairs,
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0}
