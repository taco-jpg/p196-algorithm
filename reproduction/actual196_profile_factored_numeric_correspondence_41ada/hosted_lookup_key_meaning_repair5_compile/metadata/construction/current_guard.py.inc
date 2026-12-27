def require_dependencies(package, plan):
    historical_package = package / 'history/accepted_lookup_key_meaning_repair2_operations'
    historical_plan = pinned_json(historical_package, 'plan.json',
                                  '5f3cadce90b669d59218eb8b452028677447988350c0f7889d7365b38f53a97e')
    accepted = require_repair2_dependencies(historical_package, historical_plan)
    contract = pinned_json(package, 'material_source_repair_contract.json',
                           plan['material_source_repair_contract_sha256'])
    need(contract['schema'] == 'p196-factored-structural-repair5-compile-binding-v1' and
         contract['status'] == 'BOUND_ROOT_REVIEWED_REPAIR5_REPAIR4_INTAKE_CLOSED' and
         contract['module'] == plan['module'] == MODULE and
         contract['module_count'] == plan['module_count'] == 1 and
         contract['endpoint_count'] == plan['endpoint_count'] == 4 and
         contract['endpoints'] == plan['endpoints'] and
         contract['source_commit'] == plan['compile_preparation_commit'] ==
         '394edfc9973684d8f4f7120af590a9fcb8cc383d' and
         contract['source']['sha256'] == plan['source_sha256'] ==
         '29c6e9728aed2394a9d934021616ae6e721f78288b6cac589f8e06600f89e5eb' and
         contract['source']['bytes'] == plan['source_bytes'] == 24193 and
         contract['lookup_key_meaning_repair_index'] == plan['lookup_key_meaning_repair_index'] == 5,
         'Only the exact independently reviewed structural repair5 source is current')
    review = json.loads(read(package, contract['source_API']))
    request = json.loads(read(package, contract['source_review_request']))
    root_review = json.loads(read(package, contract['root_source_adoption']))
    need(canonical(request['required_fields']) == canonical(contract['required_source_API_fields']),
         'All twenty actual source/API consumer fields are exact')
    for key, value in contract['required_source_API_fields'].items():
        need(key in review and canonical(review[key]) == canonical(value), 'Current source API field: ' + key)
    for key, value in contract['required_root_source_fields'].items():
        need(key in root_review and canonical(root_review[key]) == canonical(value), 'Root source adoption: ' + key)
    need(contract['source_API_commit'] == '4491672fa8d4724f6700f0b4e8416269768aa177' and
         contract['root_source_adoption_commit'] == plan['root_source_adoption_commit'] ==
         'a0dec73438156e5da10cf3461fe38414e845c68e' and
         contract['source_API']['sha256'] == plan['source_api_review_sha256'] and
         contract['root_source_adoption']['sha256'] == plan['root_source_adoption_sha256'] and
         review['reviewed_commit'] == root_review['source_commit'] == contract['source_commit'] and
         review['reviewed_tree'] == contract['source_tree'] == '27e4fac4d667767bd6bec25af71a0f8a1f7b2451' and
         review['source_status'] == 'UNCOMPILED' and review['current_object'] is None and
         root_review['actual_object'] is None and review['full_kernel_acceptance'] is False and
         root_review['full_kernel_acceptance'] is False,
         'The independent source verdict and separate Root adoption remain source-only')
    inventory = pinned_json(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    inputs = pinned_json(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    requirements = pinned_json(package, 'requirements.json', plan['requirements_sha256'])
    contracts = pinned_json(package, 'acceptance_contracts.json', plan['acceptance_contracts_sha256'])
    binding = pinned_json(package, 'dependency_binding.json', plan['dependency_binding_sha256'])
    old_inventory = pinned_json(historical_package, 'compile_source/harness/import_inventory.json',
                                historical_plan['inventory_sha256'])
    donor_plan = json.loads(read(package, contract['donor_plan']))
    donor_requirements = json.loads(read(package, contract['donor_requirements']))
    donor_inputs = json.loads(read(package, contract['donor_inputs']))
    need(contract['donor_commit'] == '98287de191412d8230829250e494dbccb1a07570' and
         contract['historical_gate_package'] == 'history/accepted_lookup_key_meaning_repair2_operations' and
         accepted['accepted_dependency_modules'] == inventory['accepted_dependency_modules'] ==
         binding['dependency_count'] == contracts['dependency_count'] == 87 and
         accepted['complete_target_closure'] == inventory['prospective_total_module_closure'] ==
         binding['complete_closure_count'] == contracts['target_closure'] == 88 and
         donor_plan['protected_paths'] == donor_requirements['required_paths'] ==
         len(donor_requirements['destinations']) == len(donor_inputs['protected_files']) == 2451 and
         donor_plan['distinct_payloads'] == len(donor_requirements['contents']) ==
         donor_requirements['distinct_payloads'] == 1475 and
         canonical(inventory['modules']) == canonical(old_inventory['modules']),
         'The exact accepted87 imports and repair4 donor boundary remain bound')
    source_inventory = json.loads(read(package, contract['source_inventory']))
    preparation = json.loads(read(package, contract['source_preparation']))
    derivation = json.loads(read(package, contract['source_derivation']))
    source = read(package, {'path': 'compile_source/ProfileFactoredNumericCorrespondence.lean.txt',
                           'sha256': plan['source_sha256'], 'bytes': 24193,
                           'git_blob': '1784a455caeda9b9f6c4b801dcd80058d82155b4'})
    need(preparation['source']['sha256'] == derivation['current_source']['sha256'] == digest(source) and
         preparation['source']['bytes'] == derivation['current_source']['bytes'] == 24193 and
         preparation['accepted_imports'] == source_inventory['accepted_dependency_modules'] == 87 and
         preparation['total_closure'] == source_inventory['prospective_total_module_closure'] == 88 and
         canonical(source_inventory['modules']) == canonical(inventory['modules']) and
         preparation['ordered_endpoints'] == review['ordered_endpoints'] == plan['endpoints'] and
         len(derivation['operations']) == preparation['changes'] == review['exact_source_edits'] == 2 and
         review['exact_forward_and_inverse'] is True and
         contracts['source_sha256'] == binding['source_sha256'] == inputs['source_sha256'] == plan['source_sha256'] and
         inventory['source_sha256'] == plan['source_sha256'] and inventory['source_bytes'] == 24193 and
         contracts['source_API_review']['sha256'] == contract['source_API']['sha256'],
         'Actual repair5 preparation schemas bind the unchanged source and ordered endpoints')
    read(package, contract['source_endpoints'])
    progress = json.loads(read(package, contract['progress']))
    limits = json.loads(read(package, contract['resource_limits']))
    fixed_limits = {'wall_seconds': 60, 'address_space_bytes': 8589934592, 'jobs': 1, 'stack_kib': 262144,
                    'max_rec_depth': 10000, 'max_heartbeats': 4000000,
                    'warning_as_error': True, 'limits_increased': False}
    need(canonical(limits) == canonical(contract['limits']) == canonical(fixed_limits) and
         review['resource_limits'] == preparation['compile_limits'] ==
         {'seconds': 60, 'address_space_limit_bytes': 8589934592, 'lean_threads': 1,
          'stack_kib': 262144, 'fatal_warnings': True} and
         review['global_maxHeartbeats'] == 4000000 and review['global_maxRecDepth'] == 10000 and
         review['Elab_async'] is False and
         progress['source']['sha256'] == plan['source_sha256'] and progress['source']['bytes'] == 24193 and
         progress['maximum_calls'] == len(progress['markers']) == 24 and progress['maximum_raw_marker_bytes'] == 1062 and
         progress['mode'] == 'EXISTING_STDERR_STREAM' and progress['fixed_path'] is None and
         progress['actual_emission_observed'] is False and contract['progress_markers'] == plan['progress_markers'] == 24 and
         contract['maximum_progress_raw_bytes'] == plan['maximum_progress_raw_bytes'] == 1062,
         'Same progress markers, declared budgets and strict first-compile limits')
    old_map = {row['path']: row['sha256'] for row in donor_inputs['protected_files']}
    need(len(old_map) == 2451 and old_map ==
         {row['path']: row['sha256'] for row in donor_requirements['destinations']} and
         requirements['destinations'][:2451] == donor_requirements['destinations'] and
         inputs['protected_files'][:2451] == donor_inputs['protected_files'] and
         all(canonical(requirements['contents'][key]) == canonical(value)
             for key, value in donor_requirements['contents'].items()) and
         canonical(requirements['runtime']) == canonical(donor_requirements['runtime']) and
         canonical(requirements['artifacts']) == canonical(donor_requirements['artifacts']),
         'All2451 donor destinations and1475 locators remain exact')
    failure = json.loads(read(package, contract['independent_failure_review']))
    failure_root = json.loads(read(package, contract['root_failure_adoption']))
    primary = json.loads(read(package, contract['root_failure_verification']))
    for label, body, required in [('independent failure', failure, contract['required_independent_failure_fields']),
                                  ('Root failure adoption', failure_root, contract['required_root_failure_fields']),
                                  ('Root failure verification', primary, contract['required_primary_failure_fields'])]:
        for key, value in required.items():
            need(key in body and canonical(body[key]) == canonical(value), label + ': ' + key)
    need(failure['actual'] == failure_root['actual'] == primary['actual'] == contract['closed_predecessor_actual'] and
         failure['actual']['source_commit'] == '33e47bc63a33896c9e9333a9426d76932550cc9c' and
         failure['actual']['run_id'] == 52039696178 and failure['actual']['job_id'] == 160905280538 and
         failure['actual']['run_attempt'] == 1 and
         failure['source']['sha256'] == primary['source']['sha256'] == contract['previous_source']['sha256'] and
         failure['compile_receipt']['sha256'] == primary['receipt']['sha256'] == contract['previous_receipt_sha256'] and
         failure['compiler_log']['sha256'] == primary['compiler_log']['sha256'] == contract['previous_log_sha256'] and
         failure_root['independent_commit'] == contract['independent_failure_commit'] and
         failure_root['independent_review']['sha256'] == contract['independent_failure_review']['sha256'] and
         failure['compiler_status'] == primary['compiler_status'] == 'COMPILER_ERROR' and
         failure['compiler_returncode'] == primary['returncode'] == 1 and
         failure['actual_object'] is failure_root['actual_object'] is primary['actual_object'] is None,
         'Genuine closed repair4 failure is retained without any original or validator retry')
    additions = {}
    for row in contract['added_protections']:
        read(package, row['package'])
        add_protected(additions, {row['destination']: row['package']['sha256']})
    need(len(additions) == contract['added_protection_count'] and not set(additions).intersection(old_map),
         'Every current evidence alias uses a fresh repair5 destination')
    actual = {row['path']: row['sha256'] for row in requirements['destinations']}
    joined = dict(old_map)
    joined.update(additions)
    need(actual == joined == {row['path']: row['sha256'] for row in inputs['protected_files']} and
         len(actual) == len(requirements['destinations']) == requirements['required_paths'] ==
         len(inputs['protected_files']) == plan['protected_paths'] == contract['protected_paths'] and
         len(actual) == 2451 + contract['added_protection_count'] and
         len(requirements['contents']) == requirements['distinct_payloads'] == plan['distinct_payloads'] ==
         contract['payload_locators'] and
         contract['prospective_compile_protections'] == plan['prospective_compile_protection_entries'] == len(actual) + 1 and
         contract['current_requirements_sha256'] == plan['requirements_sha256'] and
         contract['current_execution_inputs_sha256'] == plan['execution_inputs_sha256'],
         'Exact additive current destination, payload and protection maps')
    for row in requirements['destinations']:
        content = requirements['contents'][row['content_key']]
        need(row['sha256'] == row['content_key'] == content['sha256'] and
             type(row['bytes']) is int and row['bytes'] == content['bytes'], 'Exact current payload locator')
    target = ROOT / 'anchored_successor_normalization/native/lean' / Path(*MODULE.split('.')).with_suffix('.lean')
    need(str(target) not in actual and str(target.with_suffix('.olean')) not in actual and
         contract['new_target_compiler_limit'] == plan['hosted_target_compile_limit'] == 1 and
         contract['current_source_compiler_calls'] == contract['accepted_import_compiles'] ==
         contract['accepted_import_replays'] == contract['original_retries'] == 0 and
         contract['actual_compile'] is contract['actual_object'] is contract['actual_official_acceptance'] is None,
         'Exactly one future changed-source compile; no accepted-import reruns or unbound success')
    return {'status': 'PASS_ACTUAL_NUMERIC_CLAUSE_SEMANTICS_AND_LOOKUP_REPAIR_BINDING',
            'accepted_dependency_modules': 87, 'complete_target_closure': 88,
            'protected_paths': len(actual), 'accepted_module_pins': accepted['accepted_module_pins'],
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0}
