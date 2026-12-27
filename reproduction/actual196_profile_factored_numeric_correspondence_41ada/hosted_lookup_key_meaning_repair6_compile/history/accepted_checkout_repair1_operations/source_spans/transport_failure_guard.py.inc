def require_transport_failure(package, plan):
    contract = pinned_json(package, 'transport_failure_contract.json',
                           plan['transport_failure_contract_sha256'])
    failure = json.loads(read(package, contract['verification']))
    custody = json.loads(read(package, contract['custody']))
    binding = json.loads(read(package, contract['original_binding']))
    original = json.loads(read(package, contract['original_requirements']))
    original_inputs = json.loads(read(package, contract['original_inputs']))
    current = pinned_json(package, 'requirements.json', plan['requirements_sha256'])
    need(contract['status'] == 'BOUND_PUBLISHED_HTTP403_FAILURE_CURRENT_SOURCE_NOT_COMPILED' and
         contract['module'] == MODULE and contract['source_sha256'] == plan['source_sha256'] and
         contract['source_bytes'] == plan['source_bytes'] == 22414 and
         contract['accepted_dependencies'] == 87 and contract['target_closure'] == 88 and
         contract['endpoint_count'] == 4 and
         contract['current_requirements_sha256'] == plan['requirements_sha256'] and
         contract['current_execution_inputs_sha256'] == plan['execution_inputs_sha256'],
         'Exact unchanged mathematical source and material transport-repair boundary')
    need(failure['schema'] == 'p196-factored-repair2-original-failure-verification-v1' and
         failure['status'] == 'HOSTED_PREFLIGHT_HTTP403_BEFORE_RESTORATION_OR_COMPILATION' and
         failure['source_commit'] == contract['original_activation'] ==
         '88d4725b12603fe0ea28bda395b04929cdeae244' and
         failure['run_id'] == contract['original_run_id'] == 51887352151 and
         failure['job_id'] == contract['original_job_id'] == 160420523859 and
         failure['attempt'] == contract['original_attempt'] == 1 and
         failure['mathematical_source_sha256'] == plan['source_sha256'] and
         failure['mathematical_source_bytes'] == 22414 and
         failure['restoration_started'] is False and failure['source_installation_started'] is False and
         failure['target_compiler_calls'] == failure['old_import_compiles'] == failure['official_replays'] == 0 and
         failure['actual_object'] is None and failure['actual_compile_receipt'] is None and
         failure['proof_acceptance'] is False,
         'The original HTTP403 attempt never reached this mathematical source')
    detail = failure['coordinator_failure']
    need(detail['phase'] == 'SOURCE_AND_DISPATCH_PREFLIGHT' and detail['error_class'] == 'HTTPError' and
         detail['http_status'] == 403 and detail['compile_helper_invocations'] == 0 and
         detail['no_automatic_retry'] is True and failure['no_automatic_retry'] is True,
         'Original preflight failure is closed, never silently retried')
    need(failure['original_log_acquisitions'] == custody['original_log_acquisitions'] ==
         contract['original_log_acquisitions'] == 1 and
         failure['original_decoder_invocations'] == custody['original_decoder_invocations'] ==
         contract['original_decoder_invocations'] == 1 and
         failure['original_intake_closed'] is custody['original_intake_closed'] is
         contract['original_intake_closed'] is True and
         custody['status'] == 'ORIGINAL_BYTES_PRESERVED_PROOF_NOT_ACCEPTED' and
         custody['source_commit'] == failure['source_commit'] and
         custody['run_id'] == failure['run_id'] and custody['job_id'] == failure['job_id'] and
         custody['attempt'] == 1 and custody['proof_acceptance'] is False and
         failure['original_artifact']['id'] == custody['artifact']['id'] ==
         contract['original_artifact_id'] == 17887813826 and
         failure['original_artifact']['reads'] == custody['artifact']['reads'] ==
         contract['original_artifact_reads'] == 0,
         'Published original custody, closed intake and unread artifact remain exact')
    need(binding['actual_source_commit'] == failure['source_commit'] and
         binding['actual_run_id'] == failure['run_id'] and
         binding['actual_job_id'] == failure['job_id'] and binding['actual_run_attempt'] == 1 and
         binding['actual_original_log_sha256'] == custody['log_sha256'] and
         binding['status'] == 'ACTUAL_ORIGINAL_LOG_BOUND_PENDING_SINGLE_DECODER' and
         binding['original_log_reads'] == 1 and binding['decoder_invocations'] == 0 and
         binding['artifact_downloads'] == binding['archive_scans'] == 0 and
         binding['proof_acceptance'] is False,
         'Historical pre-decode binding is preserved separately from later closed custody')
    need(original['required_paths'] == len(original['destinations']) ==
         len(original_inputs['protected_files']) == contract['original_protected_paths'] == 2374 and
         original['distinct_payloads'] == len(original['contents']) == contract['original_payloads'] == 1399 and
         {row['path']: row['sha256'] for row in original['destinations']} ==
         {row['path']: row['sha256'] for row in original_inputs['protected_files']} and
         all(row in current['destinations'] for row in original['destinations']) and
         all(canonical(current['contents'][key]) == canonical(value)
             for key, value in original['contents'].items()),
         'Every original protected row and content locator is unchanged')
    need(current['required_paths'] == contract['current_protected_paths'] == 2378 and
         current['distinct_payloads'] == contract['current_payloads'] == 1402 and
         len(contract['added_protections']) == 4,
         'Only the four explicit failure/source-review aliases are added')
    protected = {}
    for row in contract['added_protections']:
        read(package, row['package'])
        add_protected(protected, {row['destination']: row['package']['sha256']})
    need(len(protected) == 4, 'Four unique added protected paths')
    return protected

