
def require_dependencies(package, plan):
    historical_package = package / 'history/accepted_lookup_key_meaning_repair1_operations'
    historical_plan = pinned_json(historical_package, 'plan.json',
                                  '54d79a7d1d9f02afa5255a11945cc265e31d9800c8388ff275daa009e9e3d850')
    accepted = require_previous_dependencies(historical_package, historical_plan)
    contract = pinned_json(package, 'material_source_repair_contract.json',
                           plan['material_source_repair_contract_sha256'])
    need(contract['schema'] == 'p196-factored-elaboration-repair2-compile-binding-v1' and
         contract['status'] == 'BOUND_REVIEWED_ELABORATION_REPAIR2_OLD_INTAKES_CLOSED' and
         contract['module'] == plan['module'] == MODULE and
         contract['module_count'] == plan['module_count'] == 1 and
         contract['endpoint_count'] == plan['endpoint_count'] == 4 and
         contract['endpoints'] == plan['endpoints'] and
         contract['source_commit'] == plan['compile_preparation_commit'] ==
         '59f3e4ddc147d02cb8015c9c101a6ffba58be34d' and
         contract['source']['sha256'] == plan['source_sha256'] ==
         '77bb13f15bf9a0b4f6ce2902b0db589078beaf1ca41f9c1055780c040de8f723' and
         contract['source']['bytes'] == plan['source_bytes'] == 22937 and
         contract['repair_index'] == plan['repair_index'] == 4 and
         contract['lookup_key_meaning_repair_index'] == plan['lookup_key_meaning_repair_index'] == 2,
         'Only the independently reviewed new elaboration repair is current')
    review = json.loads(read(package, contract['source_API']))
    request = json.loads(read(package, contract['source_review_request']))
    need(contract['required_source_API_fields'] == request['required_review_fields'] and
         len(contract['required_source_API_fields']) == 66,
         'All exact current source API consumer fields are retained')
    for key, value in contract['required_source_API_fields'].items():
        need(key in review and canonical(review[key]) == canonical(value), 'Current source API field: ' + key)
    need(review['reviewed_commit'] == contract['source_commit'] and
         contract['source_API_commit'] == contract['root_source_adoption_commit'] ==
         plan['root_source_adoption_commit'] == '0de945932f2f58fa80e4ebb78a527dc8b58f3660' and
         contract['source_API']['sha256'] == plan['source_api_review_sha256'] ==
         plan['root_source_adoption_sha256'] and review['all_checks_pass'] is True,
         'The genuine immutable Root source API verdict is bound')
    inventory = pinned_json(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    inputs = pinned_json(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    requirements = pinned_json(package, 'requirements.json', plan['requirements_sha256'])
    contracts = pinned_json(package, 'acceptance_contracts.json', plan['acceptance_contracts_sha256'])
    binding = pinned_json(package, 'dependency_binding.json', plan['dependency_binding_sha256'])
    old_inventory = pinned_json(historical_package, 'compile_source/harness/import_inventory.json',
                                historical_plan['inventory_sha256'])
    old_requirements = json.loads(read(package, contract['previous_operations_requirements']))
    old_inputs = json.loads(read(package, contract['previous_operations_inputs']))
    need(historical_plan == json.loads(read(package, contract['previous_operations_plan'])) and
         contract['previous_operations_commit'] == 'b3da51d3a420cca49d0d060fc50a9da56ed4ee29' and
         contract['previous_operations_gate_package'] ==
         'history/accepted_lookup_key_meaning_repair1_operations' and
         accepted['accepted_dependency_modules'] == inventory['accepted_dependency_modules'] ==
         binding['dependency_count'] == contracts['dependency_count'] == 87 and
         accepted['complete_target_closure'] == inventory['prospective_total_module_closure'] ==
         binding['complete_closure_count'] == contracts['target_closure'] == 88 and
         accepted['protected_paths'] == old_requirements['required_paths'] ==
         len(old_requirements['destinations']) == len(old_inputs['protected_files']) == 2398 and
         len(old_requirements['contents']) == old_requirements['distinct_payloads'] == 1422 and
         canonical(inventory['modules']) == canonical(old_inventory['modules']),
         'The entire accepted dependency gate and all 87 accepted pairs remain exact')
    record = json.loads(read(package, contract['source_record']))
    source_inventory = json.loads(read(package, contract['source_inventory']))
    source = read(package, {'path': 'compile_source/ProfileFactoredNumericCorrespondence.lean.txt',
                           'sha256': plan['source_sha256'], 'bytes': 22937})
    need(record['source']['sha256'] == source_inventory['source_sha256'] == digest(source) and
         source_inventory['source_bytes'] == 22937 and source_inventory['accepted_dependency_modules'] == 87 and
         source_inventory['prospective_total_module_closure'] == 88 and
         canonical(source_inventory['modules']) == canonical(inventory['modules']) and
         record['four_endpoint_statements_byte_identical'] is True and
         record['all_existing_definitions_byte_identical'] is True and
         record['original_87_import_rows_exact'] is True and
         record['same_M_rc_z_last_ids_assignment_retained'] is True and
         record['actual_numeric_interpretation_remains_required'] is True and
         record['current_new_source_compiler_calls'] == 0 and
         contracts['source_sha256'] == binding['source_sha256'] == plan['source_sha256'] and
         contracts['source_API_review']['sha256'] == contract['source_API']['sha256'],
         'Current mathematical source and precise conditional scope are retained')
    progress = json.loads(read(package, contract['progress']))
    limits = json.loads(read(package, contract['resource_limits']))
    fixed_limits = {'wall_seconds': 60, 'address_space_bytes': 8589934592, 'jobs': 1, 'stack_kib': 262144,
                    'max_rec_depth': 10000, 'max_heartbeats': 4000000,
                    'warning_as_error': True, 'limits_increased': False}
    need(canonical(limits) == canonical(contract['limits']) == canonical(review['limits']) ==
         canonical(record['resource_limits']) == canonical(fixed_limits) and
         progress['source']['sha256'] == plan['source_sha256'] and
         progress['source']['bytes'] == 22937 and progress['maximum_calls'] == len(progress['markers']) == 24 and
         progress['maximum_raw_marker_bytes'] == 1062 and progress['mode'] == 'EXISTING_STDERR_STREAM' and
         progress['fixed_path'] is None and progress['actual_emission_observed'] is False and
         contract['progress_markers'] == plan['progress_markers'] == 24 and
         contract['maximum_progress_raw_bytes'] == plan['maximum_progress_raw_bytes'] == 1062,
         'All progress markers and the original strict resource limits remain fixed')
    old_map = {row['path']: row['sha256'] for row in old_inputs['protected_files']}
    need(old_map == {row['path']: row['sha256'] for row in old_requirements['destinations']} and
         all(row in requirements['destinations'] for row in old_requirements['destinations']) and
         all(canonical(requirements['contents'][key]) == canonical(value)
             for key, value in old_requirements['contents'].items()) and
         canonical(requirements['runtime']) == canonical(old_requirements['runtime']) and
         canonical(requirements['artifacts']) == canonical(old_requirements['artifacts']),
         'All 2398 original destinations, 1422 locators and runtime/artifact descriptors remain exact')
    prior = json.loads(read(package, contract['original_failure_receipt']))
    failure = json.loads(read(package, contract['original_failure_verification']))
    intake = json.loads(read(package, contract['original_failure_binding']))
    decoded = json.loads(read(package, contract['original_decoded_inventory']))
    log = read(package, contract['original_failure_log'])
    snapshot = read(package, contract['original_failure_source'])
    expected = dict(old_map)
    target = ROOT / 'anchored_successor_normalization/native/lean' / Path(*MODULE.split('.')).with_suffix('.lean')
    expected[str(target)] = contract['previous_source_sha256']
    need(prior['schema'] == 'p196-owned-new-module-local-compile-v2' and
         prior['module'] == failure['module'] == MODULE and
         prior['status'] == failure['compiler_status'] == contract['original_failure_status'] == 'COMPILER_ERROR' and
         prior['returncode'] == failure['returncode'] == contract['original_returncode'] == 1 and
         prior['source_sha256'] == failure['source_sha256'] == historical_plan['source_sha256'] ==
         contract['previous_source_sha256'] == '252b86c23759212c343112569307aade5e4d6fd9c71a9a3c0efe20c019af1218' and
         digest(snapshot) == contract['previous_source_sha256'] and len(snapshot) == 22687 and
         prior['compiler_sha256'] == COMPILER and prior['harness_sha256'] == historical_plan['harness_sha256'] and
         prior['command'] == contract['original_command'] and prior['timeout_seconds'] == 60 and
         prior['virtual_memory_limit_bytes'] == 8589934592 and
         prior['protected_inputs_before'] == prior['protected_inputs_after'] == expected and
         len(expected) == contract['previous_compile_protections'] == 2399 and
         prior['protected_inputs_unchanged'] is True and prior['official_replay'] is False and
         prior['old_import_build'] is False and 'object_sha256' not in prior and 'object_bytes' not in prior and
         prior['compiler_log_sha256'] == contract['original_failure_log']['sha256'] == digest(log),
         'The exact failed original has no accepted object or endpoint')
    need(failure['status'] == 'VERIFIED_GENUINE_COMPILER_ERROR_NO_ACCEPTED_PROOF' and
         failure['failed'] == 0 and failure['target_compiled'] is False and failure['full_kernel_acceptance'] is False and
         failure['new_theorems_accepted'] == 0 and failure['protected_prior_paths'] == 2398 and
         failure['protected_compile_paths'] == 2399 and failure['progress_markers'] == 24 and
         failure['ordinary_Lean_errors'] == 4 and
         failure['activation'] == intake['source_commit'] == contract['original_source_commit'] ==
         '9bb3e15871371e3ccefca19640876f8a6a0c6c77' and
         failure['run_id'] == intake['run_id'] == contract['original_run_id'] == 51997610796 and
         failure['job_id'] == intake['job_id'] == contract['original_job_id'] == 160770028702 and
         failure['attempt'] == intake['attempt'] == contract['original_attempt'] == 1 and
         failure['original_intake_closed'] is intake['original_intake_closed'] is True and
         intake['closed'] is True and failure['original_log_requests'] == intake['original_log_requests'] == 1 and
         failure['decoder_invocations'] == intake['decoder_invocations'] == 1 and
         failure['artifact_reads'] == intake['original_artifact_reads'] == 0 and
         contract['original_failed_target_compiler_calls'] == 4 and
         contract['original_transport_failure_compiler_calls'] == 0,
         'The actual failed run and its permanently closed original intake are bound')
    need(type(decoded) is list and len(decoded) == 23 and
         len({row['role'] for row in decoded}) == 23 and
         all(next(row for row in decoded if row['role'] == role)['status'] == 'ABSENT_FROM_THIS_EXECUTION'
             for role in ['compiler_stage_object', 'compiled_only_report']),
         'Published role metadata confirms no object or compiled-only report')
    additions = {}
    for row in contract['added_protections']:
        read(package, row['package'])
        add_protected(additions, {row['destination']: row['package']['sha256']})
    need(len(additions) == 22 and not set(additions).intersection(old_map),
         'Exactly twenty-two new evidence aliases use fresh destinations')
    actual = {row['path']: row['sha256'] for row in requirements['destinations']}
    joined = dict(old_map)
    joined.update(additions)
    need(actual == joined == {row['path']: row['sha256'] for row in inputs['protected_files']} and
         len(actual) == len(requirements['destinations']) == requirements['required_paths'] ==
         len(inputs['protected_files']) == plan['protected_paths'] == contract['protected_paths'] == 2420 and
         len(requirements['contents']) == requirements['distinct_payloads'] == plan['distinct_payloads'] ==
         contract['payload_locators'] == 1444 and
         contract['prospective_compile_protections'] == plan['prospective_compile_protection_entries'] == 2421 and
         contract['current_requirements_sha256'] == plan['requirements_sha256'] and
         contract['current_execution_inputs_sha256'] == plan['execution_inputs_sha256'],
         'The complete current restoration and compiler protection maps agree')
    for row in requirements['destinations']:
        content = requirements['contents'][row['content_key']]
        need(row['sha256'] == row['content_key'] == content['sha256'] and
             type(row['bytes']) is int and row['bytes'] == content['bytes'],
             'Every current destination has the exact retained content locator')
    need(str(target.with_suffix('.olean')) not in actual and
         contract['new_target_compiler_limit'] == plan['hosted_target_compile_limit'] == 1 and
         contract['current_source_compiler_calls'] == contract['accepted_import_compiles'] ==
         contract['accepted_import_replays'] == contract['original_retries'] == 0 and
         contract['actual_compile'] is contract['actual_object'] is contract['actual_official_acceptance'] is None,
         'Only one future changed-source compile is permitted; no existing object is recompiled')
    for descriptor in (contract['source_derivation'], contract['source_preparation_manifest'], contract['source_readback'],
                       contract['diagnostic_edit_mapping'], contract['previous_operations_contracts'],
                       contract['previous_operations_source_peer'], contract['original_failure_diagnosis']):
        read(package, descriptor)
    return {'status': 'PASS_ACTUAL_NUMERIC_CLAUSE_SEMANTICS_AND_LOOKUP_REPAIR_BINDING',
            'accepted_dependency_modules': 87, 'complete_target_closure': 88,
            'protected_paths': len(actual), 'accepted_module_pins': accepted['accepted_module_pins'],
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0}
