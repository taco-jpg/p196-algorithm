#!/usr/bin/env python3
"""Read only: require original accepted Joint evidence before restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
BOUNDARY_SHA = '89aaa0162e228a0a9b5f61af35b269afa80e12c25f6b8013c30f64913c2f91bd'
INVENTORY_SHA = '9af8242c27af85a5d68694b3c17b775adbe4813e0119708f4ab326720458a9df'
BASE_REQUIREMENTS_SHA = 'f7a6358f274230459316047c13b9ba29bde23dae5547605f48ba7430c131b334'
IMPORT_PINS_SHA = 'd1857ff9f8dee3c44d0f41d517cdd869333ee31865267680987018c205c9a109'
SOURCE_REVIEW_SHA = 'b1e114ce061932f0d779f73418e07df22308b9f3a7c5e551689fd89c55a38d9e'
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
    boundary = pinned_json(package, 'history/source_preparation/endpoint_plan.json', BOUNDARY_SHA)
    original = pinned_json(package, 'history/accepted_joint_compile/import_inventory.json', INVENTORY_SHA)
    source_pins = pinned_json(package, 'history/source_preparation/accepted_import_pins.json', IMPORT_PINS_SHA)
    base = pinned_json(package, 'history/accepted_joint_official/requirements.json', BASE_REQUIREMENTS_SHA)
    source_review = pinned_json(package, 'compile_source/independent_source_API_review.json', SOURCE_REVIEW_SHA)
    binding = pinned_json(package, 'dependency_binding.json', plan['dependency_binding_sha256'])
    contracts = pinned_json(package, 'acceptance_contracts.json', plan['acceptance_contracts_sha256'])
    inventory = pinned_json(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    inputs = pinned_json(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    requirements = pinned_json(package, 'requirements.json', plan['requirements_sha256'])
    need(binding['status'] == contracts['status'] == 'BOUND_ACTUAL_JOINT_ACCEPTANCE' and
         binding['module'] == contracts['module'] == MODULE and
         type(binding['dependency_count']) is int and binding['dependency_count'] == 83 and
         type(binding['complete_closure_count']) is int and binding['complete_closure_count'] == 84 and
         set(binding['groups']) == set(contracts['groups']) == {'joint'},
         'The actual accepted Joint proof group must be bound')
    need(boundary['status'] == 'UNCOMPILED' and boundary['module'] == MODULE and
         boundary['accepted_dependency_modules'] == 83 and boundary['prospective_total_module_closure'] == 84 and
         boundary['source_sha256'] == plan['source_sha256'] == contracts['source_sha256'] and
         source_pins['direct_p196_imports'] == ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileStrengthenedWitness'] and
         boundary['module_count'] == 1 and boundary['endpoint_count'] == 4,
         'Unchanged reviewed TransitionImage mathematical source boundary')
    need(source_review['status'] == 'PASS_PROFILE_TRANSITION_IMAGE_SOURCE_API' and
         source_review['reviewed_commit'] == contracts['source_boundary_commit'] ==
         'd5501c7cc2354a69cae92eb53c27b541fd35fd47' and
         source_review['source_sha256'] == plan['source_sha256'] and source_review['module'] == MODULE and
         source_review['accepted_imports'] == 83 and source_review['prospective_closure'] == 84 and
         source_review['compiler_calls'] == source_review['checker_calls'] == 0 and
         contracts['source_API_review']['sha256'] == plan['source_api_review_sha256'] == SOURCE_REVIEW_SHA,
         'Actual independent source review without target verification')
    need(original['status'] == 'BOUND_ACTUAL_ACCEPTED_DEPENDENCIES' and
         original['module'] == contracts['groups']['joint']['module'] and
         original['source_sha256'] == contracts['groups']['joint']['source_sha256'] and
         original['accepted_dependency_modules'] == 82 and original['prospective_total_module_closure'] == 83 and
         source_pins['accepted_dependency_modules'] == 83 and
         source_pins['prospective_total_module_closure'] == 84,
         'Exact accepted Joint parent inventory and original eighty-three-pair source boundary')
    need(inventory['status'] == 'BOUND_ACTUAL_ACCEPTED_DEPENDENCIES' and
         inventory['module'] == MODULE and inventory['source_sha256'] == boundary['source_sha256'] and
         inventory['direct_p196_imports'] == inventory['direct_imports'] == source_pins['direct_p196_imports'] and
         type(inventory['accepted_dependency_modules']) is int and inventory['accepted_dependency_modules'] == 83 and
         type(inventory['prospective_total_module_closure']) is int and inventory['prospective_total_module_closure'] == 84 and
         inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,
         'Actual inventory adds only the already accepted Joint module')
    pairs, protected = {}, {}
    for group in ('joint',):
        desc, contract = binding['groups'][group], contracts['groups'][group]
        need(set(desc) == {'primary', 'official', 'invocation', 'compile', 'compiler_log',
                           'kernel_log', 'audit_log', 'audit_query', 'independent_review'},
             'Complete original proof evidence')
        raw = {key: read(package, value) for key, value in desc.items()}
        primary, official, invocation, compile_receipt = (
            json.loads(raw[key]) for key in ('primary', 'official', 'invocation', 'compile'))
        acceptance = json.loads(raw['independent_review'])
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
             primary['plan_sha256'] == invocation['plan_sha256'] and
             primary['wrapper_sha256'] == invocation['wrapper_sha256'] and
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
                        compile_receipt['protected_inputs_before']):
            add_protected(protected, records)

    original_rows = {row['module']: row for row in original['modules']}
    rows = {row['module']: row for row in inventory['modules']}
    need(len(original_rows) == 82 and len(rows) == len(pairs) == 83 and
         set(rows) == set(pairs) == set(source_pins['accepted_module_pins']) and
         set(rows) - set(original_rows) == {contracts['groups']['joint']['module']} and
         canonical(pairs) == canonical(source_pins['accepted_module_pins']),
         'Exactly the original eighty-two modules plus accepted Joint')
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
         type(inputs['dependency_count']) is int and inputs['dependency_count'] == 83 and
         type(inputs['complete_closure_count']) is int and inputs['complete_closure_count'] == 84 and
         inputs['import_inventory_sha256'] == plan['inventory_sha256'] and
         inputs['old_import_compiles'] == inputs['old_import_replays'] == 0 and
         inputs['new_target_compile_executed'] is False, 'Exact new compile input boundary')
    actual = {}
    for row in inputs['protected_files']:
        need(row['path'] not in actual, 'No duplicate compile protection path')
        add_protected(actual, {row['path']: row['sha256']})
    need(type(plan['protected_paths']) is int and plan['protected_paths'] == 1566 and
         len(actual) == plan['protected_paths'], 'Actual complete protected count')
    for row in base['destinations']:
        add_protected(protected, {row['path']: row['sha256']})
    for group, desc in binding['groups'].items():
        for key, record in desc.items():
            suffix = '.json' if key in {'primary', 'official', 'invocation', 'compile', 'independent_review'} else (
                '.lean.txt' if key == 'audit_query' else '.log')
            path = ROOT / 'profile_transition_image/first_compile/actual_dependency_evidence' / group / (key + suffix)
            add_protected(protected, {str(path): record['sha256']})
    add_protected(protected, {str(ROOT / 'profile_transition_image/first_compile/source_api_review.json'): SOURCE_REVIEW_SHA})
    need(canonical(actual) == canonical(protected),
         'Exact original accepted and actual-binding protection union')
    destinations = requirements['destinations']
    restored = {row['path']: row['sha256'] for row in destinations}
    need(len(restored) == len(destinations) == len(actual) and
         canonical(restored) == canonical(actual) and
         requirements['required_paths'] == plan['protected_paths'] and
         requirements['accepted_dependencies'] == 83 and requirements['target_closure'] == 84 and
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
    need(target_object not in actual, 'The new TransitionImage object must not be supplied as an input')
    need(canonical(requirements['artifacts']) == canonical(base['artifacts']) and
         canonical(requirements['runtime']) == canonical(base['runtime']),
         'Original three artifact and runtime descriptors unchanged')
    return {'status': 'PASS_ACTUAL_JOINT_BINDING',
            'accepted_dependency_modules': 83, 'complete_target_closure': 84,
            'protected_paths': len(actual), 'accepted_module_pins': pairs,
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0}
