def require_material_source_repair(package, plan, historical_plan, requirements, inputs, inventory, contracts):
    contract = pinned_json(package, 'material_source_repair_contract.json',
                           plan['material_source_repair_contract_sha256'])
    need(contract['schema'] == 'p196-factored-material-lookup-key-meaning-repair-compile-binding-v1' and
         contract['status'] == 'BOUND_REVIEWED_NEW_MATHEMATICAL_SOURCE_OLD_INTAKES_CLOSED' and
         contract['module'] == plan['module'] == MODULE and contract['module_count'] == 1 and
         contract['endpoint_count'] == 4 and contract['endpoints'] == plan['endpoints'] and
         contract['source_commit'] == plan['compile_preparation_commit'] ==
         'e0cf3cfa0209f08182ff85988dc596d33fc457fe' and
         contract['source']['sha256'] == plan['source_sha256'] ==
         '252b86c23759212c343112569307aade5e4d6fd9c71a9a3c0efe20c019af1218' and
         contract['source']['bytes'] == plan['source_bytes'] == 22687 and
         contract['repair_index'] == plan['repair_index'] == 3 and contract['lookup_key_meaning_repair_index'] == 1,
         'Only the independently reviewed material mathematical repair is current')
    review = json.loads(read(package, contract['source_API']))
    request = json.loads(read(package, contract['source_review_request']))
    need(contract['required_source_API_fields'] == request['required_review_fields'] and
         len(contract['required_source_API_fields']) == 62,
         'All exact source API consumer fields are retained')
    for key, value in contract['required_source_API_fields'].items():
        need(key in review and canonical(review[key]) == canonical(value), 'Current source API field: ' + key)
    need(review['reviewed_commit'] == contract['source_commit'] and
         contract['source_API_commit'] == '7caee7c40d45fb70f86dc345a543e114cb0fa39e' and
         contract['source_API']['sha256'] == plan['source_api_review_sha256'] ==
         contracts['source_API_review']['sha256'], 'Exact current independent source API identity')
    adoption = json.loads(read(package, contract['root_source_adoption']))
    need(adoption['status'] == 'ACCEPTED_SOURCE_API_ONLY_FIRST_NEW_COMPILATION_PENDING' and
         adoption['source_preparation_commit'] == contract['source_commit'] and
         adoption['source']['sha'] == plan['source_sha256'] and adoption['source']['bytes'] == 22687 and
         adoption['independent_commit'] == contract['source_API_commit'] and
         adoption['independent_review']['sha'] == contract['source_API']['sha256'] and
         adoption['accepted_imports'] == 87 and adoption['target_closure'] == 88 and
         adoption['ordered_endpoints'] == plan['endpoints'] and
         adoption['new_source_compiler_calls'] == adoption['accepted_import_compiles'] ==
         adoption['old_proof_replays'] == adoption['official_replays'] == adoption['original_reads'] == 0 and
         adoption['full_kernel_acceptance'] is False and adoption['resource_improvement_observed'] is False,
         'Root adopted source only; no compilation or resource outcome is inferred')
    record = json.loads(read(package, contract['source_record']))
    source_inventory = json.loads(read(package, contract['source_inventory']))
    source = read(package, {'path': 'compile_source/ProfileFactoredNumericCorrespondence.lean.txt',
                           'sha256': plan['source_sha256'], 'bytes': 22687})
    need(record['source']['sha256'] == source_inventory['source_sha256'] == digest(source) and
         source_inventory['source_bytes'] == 22687 and source_inventory['accepted_dependency_modules'] == 87 and
         source_inventory['prospective_total_module_closure'] == 88 and
         canonical(source_inventory['modules']) == canonical(inventory['modules']) and
         record['four_endpoint_statements_byte_identical'] is True and
         record['all_existing_definitions_byte_identical'] is True and record['original_87_import_rows_exact'] is True and
         record['entire_source_from_marker04_byte_identical'] is True and
         record['same_M_rc_z_last_ids_assignment_retained'] is True and
         record['actual_numeric_interpretation_remains_required'] is True and
         record['resource_improvement_observed'] is False and record['source_elaboration_observed'] is False,
         'Exact current source and imports retain their precise conditional theorem scope')
    progress = json.loads(read(package, contract['progress']))
    need(progress['source']['sha256'] == plan['source_sha256'] and progress['source']['bytes'] == 22687 and
         progress['maximum_calls'] == len(progress['markers']) == 24 and progress['maximum_raw_marker_bytes'] == 1062 and
         progress['mode'] == 'EXISTING_STDERR_STREAM' and progress['fixed_path'] is None and
         progress['actual_emission_observed'] is False and progress['compiler_calls'] == 0,
         'All new-source fixed progress markers remain unobserved')
    limits = {'wall_seconds': 60, 'address_space_bytes': 8589934592, 'jobs': 1, 'stack_kib': 262144,
              'max_rec_depth': 10000, 'max_heartbeats': 4000000, 'warning_as_error': True, 'limits_increased': False}
    constraints = json.loads(read(package, contract['Root_constraints']))
    need(canonical(contract['limits']) == canonical(review['limits']) == canonical(adoption['limits']) ==
         canonical(record['resource_limits']) == canonical(constraints['limits']) == canonical(limits) and
         constraints['mathematical_source_commit'] == contract['source_commit'] and
         constraints['source_API_peer_commit'] == contract['source_API_commit'] and
         constraints['new_target_compiler_limit'] == contract['new_target_compiler_limit'] == 1 and
         constraints['original_failure_compiler_calls_total'] == contract['original_failed_target_compiler_calls'] == 3 and
         constraints['prior_HTTP403_compiler_calls'] == contract['original_transport_failure_compiler_calls'] == 0 and
         constraints['old_failed_source_retry'] is False and constraints['accepted_import_recompile'] is False and
         constraints['accepted_proof_replay'] is False and constraints['original_intakes_closed'] is True,
         'Unchanged strict resources, one new call and permanently closed historical attempts')
    old_requirements = json.loads(read(package, contract['previous_checkout_requirements']))
    old_inputs = json.loads(read(package, contract['previous_checkout_inputs']))
    need(historical_plan == json.loads(read(package, contract['previous_checkout_plan'])) and
         historical_plan['source_sha256'] == contract['previous_source_sha256'] ==
         '8a68c9020335beccba253c29927026ca4cc023efb0f93c80780a3bb015fd07bf' and
         old_requirements['required_paths'] == len(old_requirements['destinations']) ==
         len(old_inputs['protected_files']) == contract['previous_protected_paths'] == 2378 and
         old_requirements['distinct_payloads'] == len(old_requirements['contents']) ==
         contract['previous_payload_locators'] == 1402 and
         all(row in requirements['destinations'] for row in old_requirements['destinations']) and
         all(canonical(requirements['contents'][key]) == canonical(value)
             for key, value in old_requirements['contents'].items()),
         'All previous 2378 destination descriptors and 1402 content locators remain exact')
    old_map = {row['path']: row['sha256'] for row in old_inputs['protected_files']}
    need(len(old_map) == 2378 and old_map == {row['path']: row['sha256'] for row in old_requirements['destinations']},
         'The old restoration and compiler input maps agree')
    prior = json.loads(read(package, contract['original_failure_receipt']))
    failure = json.loads(read(package, contract['original_failure_verification']))
    custody = json.loads(read(package, contract['original_failure_custody']))
    log = read(package, contract['original_failure_log'])
    snapshot = read(package, contract['original_failure_source'])
    expected = dict(old_map)
    target = ROOT / 'anchored_successor_normalization/native/lean' / Path(*MODULE.split('.')).with_suffix('.lean')
    expected[str(target)] = contract['previous_source_sha256']
    need(prior['schema'] == 'p196-owned-new-module-local-compile-v2' and prior['module'] == failure['module'] == MODULE and
         prior['status'] == failure['compile_status'] == contract['original_failure_status'] == 'TIMEOUT' and
         prior['returncode'] is failure['returncode'] is None and
         prior['source_sha256'] == failure['source_sha256'] == contract['previous_source_sha256'] and
         prior['compiler_sha256'] == COMPILER and prior['harness_sha256'] == historical_plan['harness_sha256'] and
         prior['command'] == contract['original_command'] and prior['timeout_seconds'] == 60 and
         prior['virtual_memory_limit_bytes'] == 8589934592 and
         prior['protected_inputs_before'] == prior['protected_inputs_after'] == expected and
         len(expected) == contract['previous_compile_protections'] == 2379 and prior['protected_inputs_unchanged'] is True and
         prior['official_replay'] is False and prior['old_import_build'] is False and
         'object_sha256' not in prior and 'object_bytes' not in prior,
         'One genuine strict failure on the old source, with no object')
    need(failure['status'] == 'VERIFIED_ORIGINAL_COMPILER_TIMEOUT_WITH_BAD_ALLOC_DIAGNOSTIC' and
         failure['source_commit'] == custody['source_commit'] == contract['original_source_commit'] ==
         'ccd6336d3aeb240628bbe9edb7f3fea645843108' and
         failure['run_id'] == custody['run_id'] == contract['original_run_id'] == 51970067249 and
         failure['job_id'] == custody['job_id'] == contract['original_job_id'] == 160682694701 and
         failure['attempt'] == custody['attempt'] == contract['original_attempt'] == 1 and
         failure['compile_receipt_sha256'] == contract['original_failure_receipt']['sha256'] and
         failure['compiler_log_sha256'] == prior['compiler_log_sha256'] == digest(log) and
         digest(snapshot) == contract['previous_source_sha256'] and len(snapshot) == 22414 and
         log == b'P196_FACTORED_DECL 00_before_Key\nP196_FACTORED_DECL 01_before_lookupKey\nP196_FACTORED_DECL 02_before_Meaning\nP196_FACTORED_DECL 03_before_lookup_key_meaning\nlibc++abi: terminating due to uncaught exception of type std::bad_alloc: std::bad_alloc\n' and
         failure['input_paths'] == 2378 and failure['protections'] == 2379 and failure['all_inputs_unchanged'] is True and
         failure['object_exported'] is False and failure['compiled_report_exported'] is False and
         failure['accepted_endpoints'] == 0 and failure['full_kernel_acceptance'] is False and
         failure['original_retry_permitted'] is False,
         'Exact original failure text and declaration interval; internal cause remains unproven')
    intake = custody['original_intake']
    need(failure['original_log_requests'] == intake['original_log_requests'] == 1 and
         failure['decoder_invocations'] == intake['decoder_invocations'] == 1 and
         failure['original_intake_closed'] is intake['original_intake_closed'] is True and
         failure['original_artifact_reads'] == intake['original_artifact_reads'] == 0 and
         intake['artifact']['id'] == contract['original_artifact_id'] == 17921045949 and
         intake['artifact']['read'] is False and custody['original_archive_read'] is False and
         custody['proof_acceptance'] is False and custody['new_object_exported'] is False and
         custody['compiled_only_report_exported'] is False and
         contract['current_source_compiler_calls'] == contract['accepted_import_compiles'] ==
         contract['accepted_import_replays'] == contract['original_retries'] == 0 and
         contract['actual_compile'] is contract['actual_object'] is contract['actual_official_acceptance'] is None,
         'Old original intake stays closed and the materially new target has not run')
    need(contract['current_requirements_sha256'] == plan['requirements_sha256'] and
         contract['current_execution_inputs_sha256'] == plan['execution_inputs_sha256'] and
         contract['protected_paths'] == requirements['required_paths'] == len(inputs['protected_files']) == 2398 and
         contract['payload_locators'] == len(requirements['contents']) == 1422 and
         contract['prospective_compile_protections'] == 2399 and len(contract['added_protections']) == 20,
         'Exactly twenty new source and failed-compile evidence aliases are appended')
    additions = {}
    for row in contract['added_protections']:
        read(package, row['package'])
        add_protected(additions, {row['destination']: row['package']['sha256']})
    need(len(additions) == 20 and not set(additions).intersection(old_map), 'No historical path is overwritten')
    for descriptor in (contract['source_derivation'], contract['source_preparation_manifest'],
                       contract['previous_checkout_contracts'], contract['previous_checkout_source_peer']):
        read(package, descriptor)
    return additions

