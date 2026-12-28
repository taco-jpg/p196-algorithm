#!/usr/bin/env python3
"""Read only: bind the accepted Core closure before Current398 restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'current398_final_label_cut_0001/elaboration_repair1_first_compile'
MODULE = 'P196.FoldedDFAMonitor.NativeRefinements.Current398FinalLabelCut0001'
ADDITIONAL_MODULE = 'P196.FoldedDFAMonitor.NativeRefinements.Current398SixCollisionObstruction0001'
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

def typed_equal(left, right):
    if type(left) is not type(right):
        return False
    if isinstance(left, dict):
        return set(left) == set(right) and all(typed_equal(left[k], right[k]) for k in left)
    if isinstance(left, list):
        return len(left) == len(right) and all(typed_equal(a, b) for a, b in zip(left, right))
    return left == right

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
    need(binding['schema'] == 'p196-current398-final-label-cut-0001-elaboration-repair1-first-compile-accepted-import-binding-v1' and
         binding['status'] == 'BOUND_ACCEPTED_CORE_GENERIC_LENGTH_LENGTH_FIVE_AND_SIX_COLLISION_FULL_IMPORTS' and
         binding['source_api_review_pending'] is False and
         binding['source_commit'] == plan['compile_preparation_commit'] ==
         contracts['source_api']['required_subject_commit'] and
         binding['module'] == MODULE and binding['source_sha256'] == plan['source_sha256'] and
         binding['source_bytes'] == plan['source_bytes'] == 5067,
         'Exact new source and accepted-dependency binding')
    need(contracts['schema'] == 'p196-current398-final-label-cut-0001-elaboration-repair1-first-compile-acceptance-contracts-v1' and
         contracts['source_api']['required_status'] == source_review['status'] ==
         'PASS_CURRENT398_FINAL_LABEL_CUT_CONSTRUCTIVE_DECIDABILITY_REPAIR1_SOURCE_API' and
         source_review['reviewed_commit'] ==
         plan['compile_preparation_commit'], 'Exact independent source/API subject')
    for key, expected in contracts['source_api']['required_fields'].items():
        need(key in source_review and typed_equal(source_review[key], expected), 'Independent source/API selector: ' + key)
    need(contracts['source_api']['actual_review'] == binding['source_api_review'] ==
         {'path': 'compile_source/independent_source_API_review.json',
          'sha256': plan['source_api_review_sha256'],
          'bytes': (package / 'compile_source/independent_source_API_review.json').stat().st_size},
         'Same genuine source/API evidence descriptor')
    source_review_raw = (package / 'compile_source/independent_source_API_review.json').read_bytes()
    source_review_identity = {'bytes': len(source_review_raw),
        'git_blob': hashlib.sha1(b'blob ' + str(len(source_review_raw)).encode('ascii') + b'\x00' + source_review_raw).hexdigest()}
    root_contract = contracts['Root_source_api']
    root_review = json.loads(read(package, root_contract['actual_review']))
    need(root_contract['accepted_commit'] == plan['Root_source_API_commit'] and
         root_contract['actual_review'] == binding['Root_source_api_review'] ==
         {'path': 'reference/current_Root_source_API_review.json',
          'sha256': plan['Root_source_api_review_sha256'],
          'bytes': (package / 'reference/current_Root_source_API_review.json').stat().st_size},
         'Exact current Root source/API descriptor')
    for key, expected in root_contract['required_fields'].items():
        need(key in root_review and typed_equal(root_review[key], expected), 'Root source/API selector: ' + key)
    need(contracts['source_API_roles_alias_one_exact_Root_record'] is False and
         binding['source_API_roles_alias_one_exact_Root_record'] is False and
         plan['source_API_roles_alias_one_exact_Root_record'] is False and
         contracts['source_API_distinct_peer_and_Root_records'] is True and
         binding['source_API_distinct_peer_and_Root_records'] is True and
         plan['source_API_distinct_peer_and_Root_records'] is True and
         plan['source_API_unique_authority_count'] == 2 and
         source_review_raw != read(package, root_contract['actual_review']) and
         source_review['schema'] == 'p196.independent.current398_final_label_cut.constructive_decidability_repair1.source_API_review.v1' and
         root_review['schema'] == 'p196.root.current398_final_label_cut.constructive_decidability_repair1.source_API.v1' and
         source_review['status'] == 'PASS_CURRENT398_FINAL_LABEL_CUT_CONSTRUCTIVE_DECIDABILITY_REPAIR1_SOURCE_API' and
         root_review['status'] == 'PASS_ROOT_CURRENT398_FINAL_LABEL_CUT_CONSTRUCTIVE_DECIDABILITY_REPAIR1_SOURCE_API' and
         source_review['reviewed_commit'] == root_review['source']['commit'] == plan['compile_preparation_commit'] and
         source_review['reviewed_tree'] == root_review['source']['tree'] == '4e18beaf70fa10666b59ec857e786e5cb603fcfb' and
         source_review['source_sha256'] == root_review['source_sha256'] == plan['source_sha256'] and
         source_review['source_git_blob'] == root_review['source_git_blob'] == plan['source_git_blob'] and
         source_review['source_bytes'] == root_review['source_bytes'] == plan['source_bytes'] == 5067 and
         source_review['module'] == root_review['module'] == MODULE and
         source_review['endpoints'] == [ep['name'] for ep in root_review['endpoints']] == plan['endpoints'] and
         source_review['endpoint_count'] == root_review['endpoint_count'] == 2 and
         source_review['source_status'] == root_review['source_status'] == 'UNCOMPILED' and
         source_review['accepted_imports'] == root_review['accepted_imports'] == 16 and
         source_review['total_closure'] == root_review['total_closure'] == 17 and
         source_review['pending_FULL_imports'] == root_review['pending_FULL_imports'] == 0 and
         source_review['local_constructive_decidability_instance'] is root_review['local_constructive_decidability_instance'] is True and
         source_review['exact_Bool_acceptance_exposed'] is root_review['exact_Bool_acceptance_exposed'] is True and
         source_review['literal_edit_count'] == root_review['literal_edit_count'] == 1 and
         source_review['current_actual_error_sites_mapped'] == root_review['current_actual_error_sites_mapped'] == 5 and
         source_review['source_statement_changes'] == root_review['source_statement_changes'] == 0 and
         source_review['public_definition_changes'] == root_review['public_definition_changes'] == 0 and
         source_review['all_other_proof_text_unchanged'] is root_review['all_other_proof_text_unchanged'] is True and
         source_review['added_global_instance'] is root_review['added_global_instance'] is False and
         source_review['added_classical_instance'] is root_review['added_classical_instance'] is False and
         source_review['added_axioms'] is root_review['added_axioms'] is False and
         source_review['added_theorem_hypotheses'] is root_review['added_theorem_hypotheses'] is False and
         source_review['previous_sorryAx_reports_rejected'] is root_review['previous_sorryAx_reports_rejected'] is True and
         source_review['previous_scope_closed'] is root_review['previous_scope_closed'] is True and
         root_review['closed_failed_scope']['permanently_closed'] is True and
         [root_review['closed_failed_scope'][k] for k in ('original','decoder','archive')] == [1,1,0] and
         source_review['actual_compile'] is None and root_review['actual_compile_receipt'] is None and
         source_review['actual_object'] is None and root_review['actual_object'] is None and
         source_review['full_kernel_acceptance'] is root_review['full_kernel_acceptance'] is False and
         source_review['activation_authorized'] is root_review['activation_authorized'] is False and
         source_review['P196'] == root_review['P196'] == 'UNRESOLVED',
         'Distinct current constructive-decidability repair records and closed failed4932 scope')
    need(root_review['independent']['commit'] == plan['source_api_review_commit'] and
         root_review['independent']['record']['sha256'] == plan['source_api_review_sha256'] and
         root_review['independent']['record']['bytes'] == source_review_identity['bytes'] and
         root_review['independent']['record']['git_blob'] == source_review_identity['git_blob'],
         'Root current repair adoption binds the exact independent peer; genuine FULL imports remain separately pinned')

    expected_fulls = [{"alias":"generic_length","module":"P196.FoldedDFAMonitor.NativeRefinements.GenericLengthModuloMemory0001","commit":"831f3d983c12b8a9f9aaf102922e8d7b60904677","record":{"bytes":12787,"sha256":"3bd4d289df2f4f7da2feb179575395a2d2c93e2233523732a38e792a35411257","git_blob":"34197c948cbc31d5af32bb0006c262bf9ac462fa"},"source":{"bytes":6892,"sha256":"5ad7faefd10091a6a7b55fdee0bdfa2bd31f1e5a58acd5a80d72e1934626af3d","git_blob":"f23679b53a587c07a404420e9694e5a6cb8b883b"},"object":{"bytes":132760,"sha256":"83cfb822f613ec1dc1f2ea54c124ef4a8d669ebc838b090db8ad55135e2b1ba5","git_blob":"c190849406d131865fb4c6c0294c83c5557e0527"},"schema":"p196.root.generic_length_modulo_memory0001.repair1.FULL_acceptance.v1","status":"ACCEPTED_FULL_ORIGINAL_STRICT_COMPILE_SAME_OBJECT_KERNEL_AND_FRESH_AXIOM_AUDIT","accepted_imports":13,"total_closure":14,"physical_import_paths":26,"compile_protections":36,"official_protections":58,"endpoint_count":5},{"alias":"length_five","module":"P196.FoldedDFAMonitor.NativeRefinements.LengthFive398Refinement0001","commit":"348c47dcdd0f6ec8f88e6001ad513f103d0ca73d","record":{"bytes":13322,"sha256":"6e2a44b883feab91cc5accbc881d10124b747218c3b9e7ae110d8cf70f2bbd73","git_blob":"14374c36cb1ee248e013170ed943a83664b21db0"},"source":{"bytes":4159,"sha256":"f26071fb5c26fcfacffa16994c5a0a788db14b3f06d958ac83ca4fe13488512c","git_blob":"feb8fde25d481f13b227273fd2f727f114169b55"},"object":{"bytes":245624,"sha256":"6006954e3bf591fd8755ccd2d63c4fbf493563effd7ecb3391889dfa279dbcd7","git_blob":"1f523504174e69a86348ef7d8c4ea96aebb76d6f"},"schema":"p196.root.length_five398_refinement0001.FULL_acceptance.v1","status":"ACCEPTED_FULL_ORIGINAL_STRICT_COMPILE_SAME_OBJECT_KERNEL_AND_FRESH_AXIOM_AUDIT","accepted_imports":14,"total_closure":15,"physical_import_paths":28,"compile_protections":39,"official_protections":61,"endpoint_count":6},{"alias":"six_collision","module":"P196.FoldedDFAMonitor.NativeRefinements.Current398SixCollisionObstruction0001","commit":"e5471d4e6819e691e3b9e6c0697946d733dd1958","record":{"bytes":20564,"git_blob":"2f7764e6d0c424c33c2f72f2a723b97fc6577105","sha256":"d9606e6d2bbe78649960b876c19060389702824cc20d6731e047c7ea8eeb4eb9"},"source":{"bytes":18119,"sha256":"b3d0710c35b6e999e0d9c9e4d77741fe6f9655a1a4b1b82b272198026f9908ba","git_blob":"78af397db0f3efe70bd8bd3f6be8c6422a20ac5c"},"object":{"bytes":1977096,"sha256":"f89aa1048bc80c2d794b8b6c14f9684e3e265173909bf48448e53558892a4be6","git_blob":"618cc8993fa0817e70cb2f290f702adb41c451ea"},"schema":"p196.root.current398.six_collision.full_acceptance.v1","status":"PASS_ROOT_CURRENT398_SIX_COLLISION_FULL_KERNEL_ACCEPTANCE","accepted_imports":15,"total_closure":16,"physical_import_paths":30,"compile_protections":42,"official_protections":64,"endpoint_count":3}]
    need(type(contracts['additional_FULL_dependencies']) is list and
         len(contracts['additional_FULL_dependencies']) == len(binding['additional_FULL_dependencies']) == 3,
         'Exactly the genuine GenericLength, LengthFive and SixCollision FULL dependencies')
    full_contracts_by_name = {}
    full_source_objects = {}
    inventory_by_name = {row['module']: row for row in source_inventory['modules']}
    for ordinal, expected in enumerate(expected_fulls):
        full_contract = contracts['additional_FULL_dependencies'][ordinal]
        bound = binding['additional_FULL_dependencies'][ordinal]
        full_raw = read(package, full_contract['actual_review'])
        full = json.loads(full_raw)
        full_pin = {'bytes': len(full_raw), 'sha256': digest(full_raw),
            'git_blob': hashlib.sha1(b'blob ' + str(len(full_raw)).encode('ascii') + b'\x00' + full_raw).hexdigest()}
        prefix = expected['alias']
        need(full_contract['module'] == bound['module'] == expected['module'] and
             full_contract['accepted_commit'] == bound['commit'] == expected['commit'] ==
             plan[prefix + '_Root_FULL_commit'] and
             typed_equal(full_pin, expected['record']) and typed_equal(bound['record'], full_pin) and
             full_pin['sha256'] == plan[prefix + '_Root_FULL_sha256'],
             'Exact immutable additional FULL record and accepted commit')
        need(type(full_contract['required_fields']) is dict and set(full) == set(full_contract['required_fields']),
             'Exact complete accepted FULL schema field set')
        for key, expected_value in full_contract['required_fields'].items():
            need(typed_equal(full[key], expected_value), prefix + ' FULL selector: ' + key)
        need(full['schema'] == expected['schema'] and full['status'] == expected['status'] and
             full['full_kernel_acceptance'] is True and full['module'] == expected['module'] and
             full['accepted_imports'] == expected['accepted_imports'] and
             full['total_closure'] == expected['total_closure'] and
             full['physical_import_paths'] == expected['physical_import_paths'] and
             full['compile_protection_entries'] == expected['compile_protections'] and
             full['official_protection_entries'] == expected['official_protections'],
             'Genuine strict compile, same-object kernel and fresh audit acceptance')
        full_source = {'bytes': full['source_bytes'], 'sha256': full['source_sha256'], 'git_blob': full['source_git_blob']}
        full_object = {'bytes': full['object_bytes'], 'sha256': full['object_sha256'], 'git_blob': full['object_git_blob']}
        need(typed_equal(full_source, expected['source']) and typed_equal(full_object, expected['object']) and
             typed_equal(full_source, full_contract['source']) and typed_equal(full_object, full_contract['object']) and
             typed_equal(full_source, bound['source']) and typed_equal(full_object, bound['object']),
             'Exact accepted dependency source and saved object identities')
        need(typed_equal(full['actual'], full_contract['actual_tuple']) and typed_equal(full['actual'], bound['actual']) and
             full['source_commit'] == full['actual']['source_commit'] == plan[prefix + '_actual_source_commit'] and
             full['actual']['run_id'] == plan[prefix + '_actual_run_id'] and
             full['actual']['job_id'] == plan[prefix + '_actual_job_id'] and
             full['actual']['run_attempt'] == 1 and full['actual']['event'] == 'push' and
             full['actual']['provider_status'] == 'completed' and full['actual']['provider_conclusion'] == 'success',
             'Prior accepted dependency tuple stays separate from the future target tuple')
        need(full['original_requests'] == full['decoder_invocations'] == 1 and full['archive_requests'] == 0 and
             full['original_and_decoder_permanently_closed'] is True and
             full['new_target_compilations'] == full['same_object_kernel_replays'] == full['fresh_imported_axiom_audits'] == 1 and
             full['fresh_endpoint_audits'] == full['endpoint_count'] == expected['endpoint_count'] and
             full['accepted_import_compiles'] == full['source_recompiles'] == full['old_proof_replays'] == 0 and
             full['actual_compiler']['returncode'] == full['actual_kernel']['returncode'] ==
             full['actual_fresh_axiom_audit']['returncode'] == 0 and
             typed_equal(full['endpoints'], full_contract['endpoints']) and
             typed_equal(full['ordered_axioms'], full_contract['ordered_axioms']) and
             set(full['ordered_axioms']) == set(full['endpoints']) and
             all(type(full['ordered_axioms'][name]) is list and
                 set(full['ordered_axioms'][name]) <= ALLOWED_AXIOMS for name in full['endpoints']) and
             full['P196'] == 'UNRESOLVED', 'Exact completed dependency receipts and closed original scope')
        needed, pending = set(), [expected['module']]
        while pending:
            name = pending.pop()
            if name in needed:
                continue
            need(name in inventory_by_name, 'Accepted FULL dependency graph closed')
            needed.add(name)
            pending.extend(inventory_by_name[name]['direct_p196_imports'])
        need(len(needed) == expected['total_closure'] and set(full['complete_closure']) == needed and
             all(full['complete_closure'][name] ==
                 {'source': inventory_by_name[name]['source_sha256'], 'object': inventory_by_name[name]['object_sha256']}
                 for name in needed), 'Exact current dependency closure projection without proof replay')
        need(expected['module'] not in full_contracts_by_name, 'Unique additional FULL module')
        full_contracts_by_name[expected['module']] = full_contract
        full_source_objects[expected['module']] = (full_source, full_object)
    need(set(full_contracts_by_name) ==
         {'P196.FoldedDFAMonitor.NativeRefinements.GenericLengthModuloMemory0001', 'P196.FoldedDFAMonitor.NativeRefinements.LengthFive398Refinement0001', ADDITIONAL_MODULE},
         'Exact three additional accepted FULL suppliers')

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
    need(source_inventory['schema'] == 'p196-current398-final-label-cut-0001-elaboration-repair1-first-compile-import-inventory-v1' and
         source_inventory['accepted_import_module_count'] == 16 and
         source_inventory['target_closure_module_count'] == 17 and
         source_inventory['pending_import_module_count'] == 0 and
         source_inventory['source_sha256'] == plan['source_sha256'] and
         source_inventory['source_bytes'] == 5067, 'Exact accepted source inventory')
    source_rows = source_inventory['modules']
    rows = inventory['modules']
    original_by_name = {row['module']: row for row in source_rows}
    by_name = {row['module']: row for row in rows}
    custody_by_name = {row['module']: row for row in custody_inventory['modules']}
    need(len(source_rows) == len(original_by_name) == len(rows) == len(by_name) == 16 and
         set(by_name) == set(original_by_name) and
         inventory['accepted_dependency_modules'] == 16 and
         inventory['prospective_total_module_closure'] == 17 and inventory['module'] == MODULE and
         inventory['direct_p196_imports'] == source_inventory['direct_p196_imports'] ==
         [ADDITIONAL_MODULE],
         'Exact sixteen accepted imports and direct SixCollision dependency')
    pins, accepted_files = {}, {}
    aliases = {row['module']: row for row in inventory['source_path_aliases']}
    need(len(aliases) == 0 and inventory['source_path_aliases'] == binding['source_path_aliases'] == [],
         'All sixteen accepted rows use their exact canonical runtime paths')
    for name, row in by_name.items():
        source_row = original_by_name[name]
        if name in full_contracts_by_name:
            need(source_row == full_contracts_by_name[name]['accepted_module_row'], 'Exact additional FULL source/object row')
        else:
            need(source_row == custody_by_name[name], 'Exact inherited accepted custody row')
        projected = dict(source_row)
        if name in aliases:
            alias = aliases[name]
            need(alias['source_from'] == source_row['source'] and alias['object_from'] == source_row['object'] and
                 alias['source_sha256'] == source_row['source_sha256'] and
                 alias['object_sha256'] == source_row['object_sha256'], 'Path alias preserves original bytes')
            projected['original_accepted_source_path'] = source_row['source']
            projected['original_accepted_object_path'] = source_row['object']
            projected['source'], projected['object'] = alias['source_to'], alias['object_to']
        need(row == projected, 'Accepted source/object row projection')
        if name not in full_contracts_by_name:
            need(verification['source_modules_sha256'][name] == row['source_sha256'],
                 'Inherited original verification source')
        else:
            full_source, full_object = full_source_objects[name]
            need(row['source_sha256'] == full_source['sha256'] and
                 row['source_bytes'] == full_source['bytes'] and
                 row['source_git_blob'] == full_source['git_blob'] and
                 row['object_sha256'] == full_object['sha256'] and
                 row['object_bytes'] == full_object['bytes'] and
                 row['object_git_blob'] == full_object['git_blob'],
                 'Additional exact genuine FULL source and object')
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
         import_receipt['accepted_dependency_modules'] == 16 and import_receipt['target_closure_modules'] == 17 and
         len(import_receipt['protected_files']) == 32 and
         {row['path']: row for row in import_receipt['protected_files']} == accepted_files,
         'Exact minimal accepted source/object protection receipt')
    destinations = requirements['destinations']
    contents = requirements['contents']
    protected = inputs['protected_files']
    need(requirements['required_paths'] == binding['protected_paths'] == plan['protected_paths'] == 44 and
         requirements['distinct_payloads'] == binding['distinct_payloads'] == len(contents) == 44 and
         len(destinations) == len({row['path'] for row in destinations}) == 44 and
         len(protected) == len({row['path'] for row in protected}) == 44 and
         requirements['accepted_dependencies'] == inputs['dependency_count'] == 16 and
         requirements['target_closure'] == inputs['complete_closure_count'] == 17 and
         inputs['status'] == 'FROZEN_ACCEPTED_IMPORTS_ONLY' and
         requirements['source_api_review_pending'] is inputs['source_api_review_pending'] is False,
         'Exact forty-four protected inputs, sixteen imports and genuine reviews')
    expected = dict(accepted_files)
    expected[str(ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean')] = {
        'path': str(ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean'),
        'sha256': COMPILER, 'bytes': 8880}
    expected[str(ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker')] = {
        'path': str(ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'),
        'sha256': CHECKER, 'bytes': 154840392}
    evidence_paths = [
        ('accepted_imports.json', 'accepted_imports.json'),
        ('accepted_dependencies/accepted_source_inventory.json', 'reference/accepted_source_inventory.json'),
        ('accepted_dependencies/native_cnf_verification.json', 'reference/native_cnf_verification.json'),
        ('accepted_dependencies/native_cnf_canonical_summary.json', 'reference/native_cnf_canonical_summary.json'),
        ('source_api_review.json', 'compile_source/independent_source_API_review.json'),
        ('source_Root_API_review.json', 'reference/current_Root_source_API_review.json'),
        ('accepted_dependencies/generic_length_Root_FULL.json', 'reference/generic_length_Root_FULL.json'),
        ('accepted_dependencies/length_five_Root_FULL.json', 'reference/length_five_Root_FULL.json'),
        ('accepted_dependencies/six_collision_Root_FULL.json', 'reference/six_collision_Root_FULL.json'),
        ('reviewed_input/Current398FinalLabelCut0001.lean.txt', 'compile_source/Current398FinalLabelCut0001.lean.txt')]
    for destination, source in evidence_paths:
        raw = (package / relative(source)).read_bytes()
        path = str(D / relative(destination))
        expected[path] = {'path': path, 'sha256': digest(raw), 'bytes': len(raw)}
    need({row['path']: row for row in protected} == expected and
         {row['path']: {key: row[key] for key in ('path', 'sha256', 'bytes')} for row in destinations} == expected,
         'Exactly thirty-two pair files, two tools and ten evidence files')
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
    need(len(git_rows) == 29 and len(index['entries']) == 29 and
         {row['sha256']: row for row in index['entries']} == git_rows and
         index['git_tree'] == plan['checkout_payload_tree'] == transport['checkout']['git_tree'] and
         transport['checkout']['unique_payloads'] == 29 and
         transport['checkout']['index']['sha256'] == plan['checkout_payload_index_sha256'],
         'Every exact Git input is in the immutable checkout bundle')
    return {'schema': 'p196-current398-final-label-cut-0001-elaboration-repair1-first-compile-actual-dependency-readback-v1',
            'status': 'PASS_EXACT_ACCEPTED_CORE_GENERIC_LENGTH_LENGTH_FIVE_AND_SIX_COLLISION_FULL_IMPORT_BINDING',
            'accepted_dependency_modules': 16, 'complete_target_closure': 17,
            'protected_paths': 44, 'accepted_module_pins': pins,
            'source_api_review_sha256': plan['source_api_review_sha256'],
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0,
            'restoration_calls': 0, 'native_enablement': False}
