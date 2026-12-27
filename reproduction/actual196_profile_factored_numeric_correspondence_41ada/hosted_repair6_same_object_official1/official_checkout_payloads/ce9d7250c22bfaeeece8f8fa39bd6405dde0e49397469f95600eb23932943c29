#!/usr/bin/env python3
"""Read only: require the actual accepted Compact proof before restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
BOUNDARY_SHA = 'fe63e3c7a085fb938aa5902192b2d95286dd2e83da9d68498d7813a7ba423ce2'
INVENTORY_SHA = 'e837cd53875d361edc99241c8883fe34af65525b8ecad83fc81f65e8fe0c3b92'
BASE_REQUIREMENTS_SHA = 'c4f29c543d04359862b0ee38a8de1d2e439cd16d8842d8243f146f04cbb494d8'
IMPORT_PINS_SHA = '67fceff47c1c1e2e8de3aee475221fdb2ca7ed3e17b3eae8086a2b292311f553'
SOURCE_REVIEW_SHA = '958bab65aab73364b959bfbce7e59e20f82f203b145a2dc1e88201a8d218b9a5'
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
    if group == 'characterization':
        need(original['status'] == 'PASS' and
             acceptance['status'] == 'PASS_PROFILE_SEPARATOR_CHARACTERIZATION_ORIGINAL_FULL_ACCEPTANCE',
             'Genuine Characterization full acceptance')
        primary['plan_sha256'] = row['plan_sha256']
        primary['wrapper_sha256'] = row['wrapper_sha256']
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

def require_dependencies(package, plan):
    boundary = pinned_json(package, 'history/source_preparation/endpoint_plan.json', BOUNDARY_SHA)
    original = pinned_json(package, 'history/accepted_compact_compile/import_inventory.json', INVENTORY_SHA)
    source_inventory = pinned_json(package, 'history/source_preparation/import_inventory.json', IMPORT_PINS_SHA)
    need(type(source_inventory) is dict and
         source_inventory['schema'] == 'p196-compact-numeric-clause-source-import-inventory-v1' and
         source_inventory['status'] == 'SOURCE_ONLY_ORIGINAL_ACCEPTED_CLOSURE' and
         source_inventory['module'] == MODULE and
         source_inventory['source_sha256'] == plan['source_sha256'] and
         source_inventory['source_bytes'] == plan['source_bytes'] == 12883 and
         type(source_inventory['accepted_dependency_modules']) is int and
         source_inventory['accepted_dependency_modules'] == 85 and
         type(source_inventory['prospective_total_module_closure']) is int and
         source_inventory['prospective_total_module_closure'] == 86 and
         source_inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator'] and
         type(source_inventory['modules']) is list and len(source_inventory['modules']) == 85 and
         source_inventory['old_import_compiles'] == source_inventory['old_import_replays'] ==
         source_inventory['target_compile_calls'] == source_inventory['target_official_calls'] == 0 and
         source_inventory['pending_family_theorem_imported'] is False,
         'Exact original source-inventory object and accepted Compact-only graph')
    source_pins = source_inventory['modules']
    base = pinned_json(package, 'history/original_numeric_first_compile/requirements.json', BASE_REQUIREMENTS_SHA)
    source_review = pinned_json(package, 'compile_source/independent_source_API_review.json', SOURCE_REVIEW_SHA)
    binding = pinned_json(package, 'dependency_binding.json', plan['dependency_binding_sha256'])
    contracts = pinned_json(package, 'acceptance_contracts.json', plan['acceptance_contracts_sha256'])
    inventory = pinned_json(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    inputs = pinned_json(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    requirements = pinned_json(package, 'requirements.json', plan['requirements_sha256'])
    need(binding['status'] == contracts['status'] == 'BOUND_ACTUAL_COMPACT_ACCEPTANCE' and
         binding['module'] == contracts['module'] == MODULE and
         type(binding['dependency_count']) is int and binding['dependency_count'] == 85 and
         type(binding['complete_closure_count']) is int and binding['complete_closure_count'] == 86 and
         set(binding['groups']) == set(contracts['groups']) == {'compact'},
         'Only the actual accepted Compact proof group is bound')
    need(boundary['schema'] == 'p196-compact-numeric-clause-source-endpoint-plan-v1' and
         boundary['status'] == 'UNCOMPILED' and boundary['module'] == MODULE and
         boundary['accepted_dependencies'] == 85 and boundary['target_closure'] == 86 and
         boundary['source_sha256'] == plan['source_sha256'] == contracts['source_sha256'] and
         boundary['source_bytes'] == 12883 and boundary['module_count'] == 1 and
         boundary['endpoint_count'] == 6 and boundary['endpoints'] == plan['endpoints'] and
         boundary['direct_imports'] ==
         ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator'],
         'Unchanged reviewed six-endpoint mathematical source boundary')
    need(source_review['status'] == 'PASS_PROFILE_COMPACT_NUMERIC_CLAUSE_ELABORATION_REPAIR_SOURCE' and
         source_review['reviewed_commit'] == contracts['mathematical_source_commit'] ==
         'e6481f77248c68b99803ec784893f253c79df8af' and
         contracts['source_boundary_commit'] == '0516d5ed514cae49e532832f4548c7082d877d0b' and
         source_review['source_sha256'] == plan['source_sha256'] and
         source_review['source_bytes'] == boundary['source_bytes'] == 12883 and
         source_review['module'] == MODULE and source_review['accepted_dependencies'] == 85 and
         source_review['target_closure'] == 86 and source_review['endpoint_count'] == 6 and
         source_review['public_statements_unchanged'] is True and source_review['imports_unchanged'] is True and
         source_review['new_assumptions'] is False and source_review['new_axioms'] is False and
         source_review['positive_id_requirement_unchanged'] is True and
         source_review['compiler_calls'] == source_review['checker_calls'] == source_review['proof_calls'] == 0 and
         source_review['limits']['source_only'] is True and source_review['limits']['repair_is_uncompiled'] is True and
         source_review['limits']['actual_repair_object'] is None and
         source_review['limits']['actual_repair_compile_receipt'] is None and
         source_review['limits']['actual_repair_official_receipt'] is None and
         source_review['limits']['native_enablement'] is None and
         contracts['source_API_review']['sha256'] == plan['source_api_review_sha256'] == SOURCE_REVIEW_SHA,
         'Actual four-error source review and separate exact current inventory header')
    failed = contracts['original_failed_compile']
    failed_raw = {key: read(package, descriptor) for key, descriptor in failed['roles'].items()}
    need(set(failed_raw) == {'primary', 'receipt', 'compiler_log', 'source'},
         'Only the four retained original failed-source evidence roles')
    failed_primary, failed_receipt = (json.loads(failed_raw[key]) for key in ('primary', 'receipt'))
    need(failed['custody_commit'] == source_review['original_failure_custody_commit'] ==
         'ff57ad0f4de46f7f8b1834693c6d34c8da18220e' and
         failed_primary['status'] == 'PASS_ORIGINAL_COMPILER_ERROR_CUSTODY_NO_THEOREM_ACCEPTED' and
         failed_primary['original_source_commit'] == failed['source_commit'] ==
         'e34091ff807f149b9d3dff9fe177dbdcb018780a' and
         failed_primary['original_run_id'] == failed['run_id'] == 51851469306 and
         failed_primary['original_job_id'] == failed['job_id'] == 160305098012 and
         failed_primary['original_attempt'] == failed['attempt'] == 1 and
         failed_primary['actual_compiler_calls'] == failed['compiler_calls'] == 1 and
         failed_primary['actual_status'] == failed['status'] == failed_receipt['status'] == 'COMPILER_ERROR' and
         type(failed_receipt['returncode']) is int and
         failed_primary['actual_returncode'] == failed_receipt['returncode'] == 1 and
         failed_primary['actual_object'] is None and failed_primary['theorem_acceptance'] is False and
         failed_primary['full_kernel_pass'] is False and
         failed_primary['official_replays'] == failed_primary['old_import_compiles'] ==
         failed_primary['old_proof_replays'] == 0 and
         'object_sha256' not in failed_receipt and 'object_bytes' not in failed_receipt,
         'Original failed compile is preserved and supplies no accepted object')
    need(failed_primary['source_sha256'] == failed_receipt['source_sha256'] ==
         source_review['original_source_sha256'] == failed['source_sha256'] ==
         '522b592e118dbf29f8a4dec665438206a4f59e3d3e9794cb4b3cf0a83a3b9a55' and
         digest(failed_raw['source']) == failed['source_sha256'] and len(failed_raw['source']) == 12766 and
         failed['source_sha256'] != plan['source_sha256'] and
         failed_primary['compiler_receipt']['sha256'] == failed['roles']['receipt']['sha256'] and
         failed_primary['compiler_log']['sha256'] == failed_receipt['compiler_log_sha256'] ==
         digest(failed_raw['compiler_log']) and
         failed_receipt['compiler_sha256'] == COMPILER and failed_receipt['module'] == MODULE and
         failed_receipt['harness_sha256'] == '85b9f93740fee1099e932f4f9cd9de09b127f35290fb88f06bb2e0cadff0df23' and
         failed_receipt['timeout_seconds'] == 60 and failed_receipt['virtual_memory_limit_bytes'] == 8589934592 and
         failed_receipt['official_replay'] is False and failed_receipt['old_import_build'] is False and
         failed_receipt['protected_inputs_unchanged'] is True,
         'Changed source is tied to the genuine retained strict compiler error')
    failed_expected = {row['path']: row['sha256'] for row in base['destinations']}
    need(len(failed_expected) == base['required_paths'] == 1797,
         'Every original Numeric prior path remains protected')
    failed_expected[str(ROOT / 'anchored_successor_normalization/native/lean' /
                        Path(*MODULE.split('.')).with_suffix('.lean'))] = failed['source_sha256']
    need(len(failed_expected) == failed_primary['protected_inputs'] == 1798 and
         canonical(failed_receipt['protected_inputs_before']) ==
         canonical(failed_receipt['protected_inputs_after']) == canonical(failed_expected),
         'Exact original 1797 inputs plus old source survive as original receipt evidence')
    need(original['status'] == 'ORIGINAL_ACCEPTED_BASE_WITH_COMPLETED_SIBLING_RETAINED_AS_EVIDENCE' and
         original['module'] == contracts['groups']['compact']['module'] and
         original['source_sha256'] == contracts['groups']['compact']['source_sha256'] and
         original['accepted_dependency_modules'] == 84 and original['prospective_total_module_closure'] == 85 and
         type(source_pins) is list and len(source_pins) == 85,
         'Exact accepted Compact parent inventory and reviewed eighty-five-pair source boundary')
    reviewed_pairs = {row['module']: {'source': row['source_sha256'], 'object': row['object_sha256']}
                      for row in source_pins}
    need(len(reviewed_pairs) == 85, 'Unique reviewed source-pair inventory')
    need(inventory['status'] == 'BOUND_ACTUAL_ACCEPTED_DEPENDENCIES' and
         inventory['module'] == MODULE and inventory['source_sha256'] == boundary['source_sha256'] and
         inventory['direct_p196_imports'] == inventory['direct_imports'] ==
         ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator'] and
         type(inventory['accepted_dependency_modules']) is int and inventory['accepted_dependency_modules'] == 85 and
         type(inventory['prospective_total_module_closure']) is int and inventory['prospective_total_module_closure'] == 86 and
         inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,
         'Actual inventory adds only the already accepted Compact module')
    pairs, protected = {}, {}
    for group in ('compact',):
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
    need(len(original_rows) == 84 and len(rows) == len(pairs) == 85 and
         set(rows) == set(pairs) == set(reviewed_pairs) and
         set(rows) - set(original_rows) == {contracts['groups']['compact']['module']} and
         canonical(pairs) == canonical(reviewed_pairs),
         'Exactly the original eighty-four modules plus accepted Compact')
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
         type(inputs['dependency_count']) is int and inputs['dependency_count'] == 85 and
         type(inputs['complete_closure_count']) is int and inputs['complete_closure_count'] == 86 and
         inputs['import_inventory_sha256'] == plan['inventory_sha256'] and
         inputs['old_import_compiles'] == inputs['old_import_replays'] == 0 and
         inputs['new_target_compile_executed'] is False, 'Exact new compile input boundary')
    actual = {}
    for row in inputs['protected_files']:
        need(row['path'] not in actual, 'No duplicate compile protection path')
        add_protected(actual, {row['path']: row['sha256']})
    need(type(plan['protected_paths']) is int and plan['protected_paths'] == 1811 and
         len(actual) == plan['protected_paths'], 'Actual complete protected count')
    for row in base['destinations']:
        add_protected(protected, {row['path']: row['sha256']})
    for group, desc in binding['groups'].items():
        for key, record in desc.items():
            suffix = '.json' if key in {'primary', 'official', 'invocation', 'compile', 'independent_review'} else (
                '.lean.txt' if key == 'audit_query' else '.log')
            path = ROOT / 'profile_compact_numeric_clause/repair1_first_compile/actual_dependency_evidence' / group / (key + suffix)
            add_protected(protected, {str(path): record['sha256']})
    add_protected(protected, {str(ROOT / 'profile_compact_numeric_clause/repair1_first_compile/source_api_review.json'): SOURCE_REVIEW_SHA})
    for record in failed['roles'].values():
        add_protected(protected, {str(ROOT / 'profile_compact_numeric_clause/repair1_first_compile' / relative(record['path'])): record['sha256']})
    need(canonical(actual) == canonical(protected),
         'Exact original accepted and actual-binding protection union')
    destinations = requirements['destinations']
    restored = {row['path']: row['sha256'] for row in destinations}
    need(len(restored) == len(destinations) == len(actual) and
         canonical(restored) == canonical(actual) and
         requirements['required_paths'] == plan['protected_paths'] and
         requirements['accepted_dependencies'] == 85 and requirements['target_closure'] == 86 and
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
    need(target_object not in actual, 'The new numeric-clause object must not be supplied as an input')
    need(all(canonical(requirements['contents'][key]) == canonical(value) for key, value in base['contents'].items()),
         'Every original accepted content locator remains byte-exact')
    need(canonical(requirements['artifacts']) == canonical(base['artifacts']) and
         canonical(requirements['runtime']) == canonical(base['runtime']),
         'Original three artifact and runtime descriptors unchanged')
    return {'status': 'PASS_ACTUAL_COMPACT_BINDING',
            'accepted_dependency_modules': 85, 'complete_target_closure': 86,
            'protected_paths': len(actual), 'accepted_module_pins': pairs,
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0}
