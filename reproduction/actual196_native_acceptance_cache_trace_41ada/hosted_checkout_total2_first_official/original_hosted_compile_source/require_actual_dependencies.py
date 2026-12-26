#!/usr/bin/env python3
"""Read only: bind the repaired CacheTrace source/API, retained imports and closed failure before restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
MODULE = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'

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

def required_fields(document, required, role):
    need(type(document) is dict and type(required) is dict and required,
         'Typed immutable evidence object: ' + role)
    for key, expected in required.items():
        need(key in document and type(document[key]) is type(expected) and
             canonical(document[key]) == canonical(expected),
             'Exact actual evidence selector: ' + role + '/' + key)

def require_dependencies(package, plan):
    need(plan['preparation_complete'] is True and plan['missing_required_raw_inputs'] == [],
         'Offline incomplete preparation cannot authorize restoration or compilation')
    need(plan['module'] == MODULE and plan['accepted_dependencies'] == 34 and
         plan['target_closure'] == 35 and plan['endpoint_count'] == 4,
         'Only the exact CacheTrace elaboration repair1 first-new-source compile scope')
    binding = pinned_json(package, 'dependency_binding.json', plan['dependency_binding_sha256'])
    contracts = pinned_json(package, 'acceptance_contracts.json', plan['acceptance_contracts_sha256'])
    documents = {}
    for role in ('source_API', 'current_binding', 'current_binding_review', 'closed_first_compile_failure'):
        contract = contracts[role]
        value = json.loads(read(package, contract['file']))
        required_fields(value, contract['required'], role)
        documents[role] = value
    source_review = documents['source_API']
    current = documents['current_binding']
    peer = documents['current_binding_review']
    closed = documents['closed_first_compile_failure']
    historical = binding['historical_target']
    need(source_review['status'] == 'PASS_NATIVE_ACCEPTANCE_CACHE_TRACE_ELABORATION_REPAIR1_SOURCE_API' and
         source_review['reviewed_commit'] == source_review['source_commit'] ==
         binding['source_commit'] == plan['compile_preparation_commit'] and
         source_review['source_git_blob'] == binding['source']['git_blob'] and
         source_review['source_sha256'] == binding['source']['sha256'] == plan['source_sha256'] and
         source_review['source_bytes'] == binding['source']['bytes'] == plan['source_bytes'] == 19540 and
         source_review['accepted_import_module_count'] == 34 and
         source_review['pending_import_module_count'] == 0 and
         source_review['complete_target_closure'] == 35 and
         source_review['endpoints'] == binding['endpoints'] == plan['endpoints'] and
         source_review['source_compiled'] is False and source_review['full_kernel_acceptance'] is False and
         source_review['actual_object'] is None and source_review['actual_compile_receipt'] is None,
         'Exact current two-site repaired source/API; accepted imports remain unchanged')
    for field, descriptor in binding['source_preparation_API_inputs'].items():
        need(source_review[field] == digest(read(package, descriptor)),
             'Exact immutable metadata already bound by the repair source/API: ' + field)
    need(closed['source_commit'] == historical['failed_activation_commit'] and
         closed['original_source']['sha256'] == historical['source']['sha256'] and
         closed['original_source']['bytes'] == historical['source']['bytes'] and
         closed['compiler_status'] == 'COMPILER_ERROR' and closed['returncode'] == 1 and
         closed['source_errors'] == [145, 310] and closed['object'] is None and
         closed['original_target_object_absent'] is True and closed['original_intake_closed'] is True and
         closed['no_original_retry_authorized'] is True and
         closed['original_prior_protections'] == 90 and closed['original_compile_protections'] == 91,
         'Closed prior genuine compiler failure is retained, never retried or promoted')
    need(current['status'] == 'ALL34_ACTUAL_FULL_IMPORTS_BOUND_EXISTING_TARGET_SOURCE_API_RETAINED' and
         current['source_preparation_commit'] == historical['source_preparation_commit'] and
         current['source_API_commit'] == historical['source_API_commit'] and
         current['source']['sha'] == historical['source']['sha256'] and
         current['source']['bytes'] == historical['source']['bytes'] and
         current['accepted_imports'] == 34 and current['target_closure'] == 35 and
         current['endpoints'] == plan['endpoints'] and current['all_checks_pass'] is True and
         current['target_source_changed'] is False and current['target_compiled'] is False and
         current['target_full_acceptance'] is False,
         'Retained historical target binding supplies the same 34 actual parent imports')
    need(peer['status'] == 'PASS_NATIVE_ACCEPTANCE_CACHE_TRACE_ACTUAL_FULL_DEPENDENCY_AND_API_BINDING' and
         peer['reviewed_commit'] == contracts['current_binding']['commit'] and
         peer['source_preparation_commit'] == historical['source_preparation_commit'] and
         peer['source_sha256'] == historical['source']['sha256'] and
         peer['source_bytes'] == historical['source']['bytes'] and
         peer['accepted_import_module_count'] == 34 and peer['pending_import_module_count'] == 0 and
         peer['target_closure_module_count'] == 35 and peer['all_checks_pass'] is True,
         'Exact retained independent accepted-import binding; prior target fields are historical')
    original = json.loads(read(package, binding['historical_inventory']))
    actual = json.loads(read(package, binding['current_inventory']))
    inventory = pinned_json(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    need(original['accepted_import_module_count'] == 30 and original['pending_import_module_count'] == 4 and
         len(original['modules']) == 30 and len(original['pending_modules']) == 4,
         'Historical inventory retained with its exact original pending state')
    need(actual['module'] == inventory['module'] == MODULE and
         actual['accepted_import_module_count'] == 34 and actual['pending_import_module_count'] == 0 and
         actual['target_closure_module_count'] == 35 and actual['pending_modules'] == [] and
         canonical(actual['modules'][:30]) == canonical(original['modules']) and
         len(actual['modules']) == len(inventory['modules']) == 34,
         'All thirty old rows remain exact; four genuine accepted parents are added')
    accepted = {row['module']: row for row in actual['modules']}
    rows = {row['module']: row for row in inventory['modules']}
    need(len(rows) == len(accepted) == 34 and set(rows) == set(accepted) and MODULE not in rows,
         'Exact unique accepted import set')
    need(actual['direct_p196_imports'] == inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeEdgeAdmissionBridge'],
         'One unchanged direct Bridge import')
    for name, row in rows.items():
        original_row = accepted[name]
        for key in ('source_sha256', 'source_bytes', 'object_sha256', 'object_bytes', 'direct_p196_imports'):
            need(row[key] == original_row[key], 'Unchanged accepted pair and import graph: ' + name + '/' + key)
    pending_names = {row['module'] for row in original['pending_modules']}
    need(pending_names == {row['module'] for row in actual['modules'][30:]} and
         len(contracts['parent_FULL']) == len(current['current_FULL_gates']) == 4,
         'Only the four historical pending modules consume genuine parent FULL')
    full_pairs = {}
    for contract in contracts['parent_FULL']:
        value = json.loads(read(package, contract['file']))
        required_fields(value, contract['required'], 'parent_FULL/' + contract['label'])
        name = value['module']
        need(name in pending_names and name not in full_pairs and value['full_kernel_acceptance'] is True and
             value['source_sha256'] == rows[name]['source_sha256'] and
             value['object_sha256'] == rows[name]['object_sha256'] and
             value['object_bytes'] == rows[name]['object_bytes'] and
             accepted[name]['full_acceptance_commit'] == contract['commit'] and
             accepted[name]['full_acceptance']['sha256'] == contract['file']['sha256'] and
             accepted[name]['full_acceptance']['bytes'] == contract['file']['bytes'],
             'Same actual accepted parent object and source')
        full_pairs[name] = {'source': value['source_sha256'], 'object': value['object_sha256']}
    need(set(full_pairs) == pending_names, 'Every historical pending module is now genuinely FULL')
    edge_api = json.loads(read(package, binding['edge_repair_API']))
    need(edge_api['status'] == 'PASS_NATIVE_EDGE_ACCEPTANCE_CONTINUATION_ELABORATION_REPAIR_SOURCE_API' and
         edge_api['source_sha256'] == rows['P196.FoldedDFAMonitor.NativeEncodingCompleteness.EdgeAcceptanceContinuation']['source_sha256'],
         'Exact reviewed Edge repair is used, never the rejected old source')
    reached, active = set(), set()
    def visit(name):
        need(name in rows and name not in active, 'Closed acyclic import graph')
        if name in reached:
            return
        active.add(name)
        for child in rows[name]['direct_p196_imports']:
            visit(child)
        active.remove(name)
        reached.add(name)
    for name in inventory['direct_p196_imports']:
        visit(name)
    need(reached == set(rows), 'Every accepted import is in the exact reachable closure')
    prepared = json.loads(read(package, binding['prepared_imports']))
    requirements = pinned_json(package, 'requirements.json', plan['requirements_sha256'])
    inputs = pinned_json(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    need(prepared['status'] == 'PREPARED_EXACT_34_ACCEPTED_IMPORT_PAIRS_TARGET_UNCOMPILED' and
         prepared['accepted_modules'] == 34 and prepared['target_closure'] == 35 and
         prepared['required_paths'] == prepared['distinct_payloads'] == len(prepared['destinations']) ==
         len(prepared['contents']) == 68 and prepared['all_new_checks_pass'] is True,
         'Exact Root-prepared physical import restoration')
    need(requirements['destinations'][:68] == prepared['destinations'] and
         all(requirements['contents'][key] == value for key, value in prepared['contents'].items()) and
         requirements['runtime'] == prepared['runtime'] == plan['runtime'],
         'Every original physical destination and complete payload locator is preserved')
    destinations = requirements['destinations']
    protected = {row['path']: row['sha256'] for row in destinations}
    need(len(protected) == len(destinations) == requirements['required_paths'] ==
         binding['protected_paths'] == plan['protected_paths'] and
         len(requirements['contents']) == requirements['distinct_payloads'] ==
         binding['distinct_payloads'] == plan['distinct_payloads'] and
         inputs['protected_files'] == [{key: row[key] for key in ('path', 'sha256', 'bytes')} for row in destinations],
         'All current restoration paths and unique payload counts are literal-consistent')
    for row in destinations:
        content = requirements['contents'][row['content_key']]
        need(row['sha256'] == row['content_key'] == content['sha256'] and row['bytes'] == content['bytes'],
             'Exact protected destination-to-payload mapping')
    for name, row in rows.items():
        for role in ('source', 'object'):
            location = str(ROOT / relative(row[role]))
            need(protected.get(location) == row[role + '_sha256'],
                 'Every actual accepted source/object pair is protected')
    endpoint_plan = pinned_json(package, 'compile_source/harness/endpoint_plan.json', plan['endpoint_plan_sha256'])
    need(endpoint_plan['module'] == MODULE and endpoint_plan['source_sha256'] == plan['source_sha256'] and
         endpoint_plan['source_bytes'] == 19540 and endpoint_plan['endpoint_count'] == 4 and
         endpoint_plan['endpoints'] == plan['endpoints'] and
         endpoint_plan['dependencies'] == list(rows) and endpoint_plan['complete_closure_count'] == 35,
         'All four ordered target endpoints and current import scope')
    checkout = pinned_json(package, 'checkout_payload_index.json', plan['checkout_payload_index_sha256'])
    expected = {}
    for value in requirements['contents'].values():
        payload = value if value['kind'] == 'git_blob' else value.get('carrier')
        if payload is None:
            continue
        row = {'sha256': payload['sha256'], 'git_blob': payload['blob'], 'bytes': payload['bytes']}
        need(payload['repository'] == plan['repository'] and
             (row['sha256'] not in expected or expected[row['sha256']] == row),
             'Consistent original repository checkout payload')
        expected[row['sha256']] = row
    observed = {row['sha256']: row for row in checkout['entries']}
    need(observed == expected and len(observed) == len(checkout['entries']) == plan['checkout_payload_count'] and
         checkout['git_tree'] == plan['checkout_payload_tree'] and
         checkout['origin_requirements']['sha256'] == plan['requirements_sha256'] and
         sum(row['bytes'] for row in observed.values()) == plan['checkout_payload_bytes'],
         'Exact bounded immutable checkout bundle')
    return {'status': 'PASS_EXACT_CURRENT_CACHE_TRACE_FULL_IMPORT_BINDING',
            'accepted_dependency_modules': 34, 'complete_target_closure': 35,
            'protected_paths': len(protected),
            'accepted_module_pins': {name: {'source': row['source_sha256'], 'object': row['object_sha256']} for name, row in rows.items()},
            'source_API_commit': contracts['source_API']['commit'],
            'current_binding_commit': contracts['current_binding']['commit'],
            'current_binding_review_commit': contracts['current_binding_review']['commit'],
            'four_parent_FULL_objects_bound': True, 'original_physical_import_paths': 68,
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0}
