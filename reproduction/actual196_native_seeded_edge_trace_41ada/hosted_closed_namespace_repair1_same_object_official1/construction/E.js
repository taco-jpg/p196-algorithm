function(S,D,make,H) {
  const {clone,need,check,raw,oldRaw,alias,put,json,derive,py}=make(S,D,H),C=S.constants;
  S.dispatch_keys=[
    "plan_sha256","coordinator_sha256","source_manifest_sha256","restorer_sha256","requirements_sha256",
    "actual_compile_binding_sha256","original_compile_Root_acceptance_sha256","original_compile_peer_sha256",
    "original_stage_materialization_sha256","execution_inputs_sha256","workflow_sha256","compile_contract_sha256",
    "source_api_review_sha256","endpoint_plan_sha256","inventory_sha256","accepted_import_receipt_sha256",
    "checkout_payload_index_sha256","checkout_transport_contract_sha256","source_Root_API_adoption_sha256",
    "constructor_full_acceptance_sha256","finite_trace_full_acceptance_sha256",
    "official_wrapper_sha256","official_helper_sha256","stdout_producer_sha256",
    "owned_decoder_source_sha256","owned_decoder_contract_sha256",
    "expected_official_protection_shape_sha256","original_compile_plan_sha256","restoration_additions_sha256"
  ];
  const bindings="    bindings = {\n"+S.dispatch_keys.map(k=>{
    const v=k==="plan_sha256"?"PLAN_SHA":k==="coordinator_sha256"?"digest(Path(__file__))":
      k==="source_manifest_sha256"?"digest(package / 'source_manifest.json')":"plan['"+k+"']";
    return "        '"+k+"': "+v+",";}).join("\n")+"\n    }\n";
  const gate=String.raw`def bind_original_compile(package, plan, evidence):
    binding = load_json(package / 'actual_compile_binding.json', plan['actual_compile_binding_sha256'])
    root = load_json(package / 'original_compile_acceptance/Root_strict_acceptance.json',
                     plan['original_compile_Root_acceptance_sha256'])
    peer = load_json(package / 'original_compile_acceptance/independent_review.json',
                     plan['original_compile_peer_sha256'])
    expected_root = __ROOT_EXPECTED__
    expected_peer = __PEER_EXPECTED__
    for label, record, fields in [('Root', root, expected_root), ('independent', peer, expected_peer)]:
        for key, wanted in fields.items():
            observed = record[key]
            need(type(observed) is type(wanted) and observed == wanted,
                 'Exact current strict compile acceptance consumer: ' + label + '/' + key)
    need(binding['status'] == 'BOUND_ACCEPTED_ORIGINAL_COMPILE_TO_DISTINCT_SAME_OBJECT_OFFICIAL_ONLY' and
         binding['actual_compile_acceptance_pending'] is False and
         binding['original_compile_tuple'] == plan['original_compile_tuple'] and
         binding['current_Root_compile_acceptance']['sha256'] == plan['original_compile_Root_acceptance_sha256'] and
         binding['current_compile_peer']['sha256'] == plan['original_compile_peer_sha256'] and
         binding['current_Root_compile_acceptance']['commit'] == plan['original_compile_Root_acceptance_commit'] and
         binding['current_compile_peer']['commit'] == plan['original_compile_peer_commit'] and
         root['independent_review']['sha256'] == plan['original_compile_peer_sha256'] and
         root['compile_receipt']['sha256'] == peer['compile_receipt_sha256'] == plan['compile_receipt_sha256'] and
         root['compiled_only_report']['sha256'] == peer['compile_report_sha256'] == plan['compiled_report_sha256'],
         'Genuine current Root and independent strict acceptance bind the original receipt and report')
    need(binding['source']['sha256'] == root['source']['sha256'] == plan['source_sha256'] and
         binding['source']['bytes'] == root['source']['bytes'] == plan['source_bytes'] and
         binding['source']['git_blob'] == root['source']['git_blob'] == plan['source_git_blob'] and
         binding['object']['sha256'] == root['object']['sha256'] == plan['object_sha256'] and
         binding['object']['bytes'] == root['object']['bytes'] == plan['object_bytes'] and
         binding['object']['git_blob'] == root['object']['git_blob'] == plan['object_git_blob'] and
         binding['planned_new_target_compiles'] == 0 and binding['full_kernel_acceptance'] is False,
         'The exact saved object is only strictly compiled; no existing FULL or permission to recompile')
    checked(package / 'original_compile_evidence/raw_exports/compiler_stage_receipt.raw',
            plan['compile_receipt_sha256'], root['compile_receipt']['bytes'])
    checked(package / 'original_compile_evidence/raw_exports/compiled_only_report.raw',
            plan['compiled_report_sha256'], root['compiled_only_report']['bytes'])
    observed = {
        'status': 'PASS_BOUND_ACCEPTED_ORIGINAL_COMPILE_FOR_OFFICIAL_ONLY',
        'module': MODULE, 'original_compile_tuple': binding['original_compile_tuple'],
        'source': root['source'], 'object': root['object'],
        'Root_strict_acceptance_sha256': plan['original_compile_Root_acceptance_sha256'],
        'independent_strict_acceptance_sha256': plan['original_compile_peer_sha256'],
        'compile_receipt_sha256': plan['compile_receipt_sha256'],
        'compile_report_sha256': plan['compiled_report_sha256'],
        'original_protected_paths': 123, 'actual_compile_protections': 124,
        'accepted_dependencies': 40, 'complete_target_closure': 41,
        'original_compiler_invocations': 1, 'original_wrapper_invocations': 1,
        'original_kernel_replays': 0, 'original_imported_axiom_audits': 0,
        'compiler_calls': 0, 'checker_calls': 0, 'old_validators_replayed': 0,
        'full_kernel_acceptance': False}
    dump(evidence / 'actual_compile_acceptance.json', observed)
    return binding

`;
  const execution=String.raw`def execute(package, evidence, state):
    plan = load_json(package / 'plan.json', PLAN_SHA)
    need(plan['status'] == 'BOUND_ACCEPTED_STRICT_OBJECT_SAME_OBJECT_OFFICIAL_ONLY_PENDING_ACTIVATION' and
         plan['module'] == MODULE and plan['module_count'] == 1 and plan['endpoint_count'] == 2 and
         plan['endpoints'] == __ENDPOINTS__ and
         plan['accepted_dependencies'] == plan['required_dependencies'] == 40 and plan['target_closure'] == 41 and
         plan['protected_paths'] == PROTECTED_COUNT and plan['original_compile_protection_entries'] == 124 and
         plan['restored_paths'] == __RESTORED__ and
         plan['hosted_target_compile_limit'] == plan['planned_new_target_compiles'] == 0 and
         plan['planned_same_object_kernel_replays'] == plan['planned_fresh_imported_axiom_audits'] == 1 and
         plan['official_timeout_per_step'] == 60 and plan['address_space_limit_bytes'] == 8589934592 and
         plan['lean_threads'] == 1 and plan['stack_kib'] == 262144 and plan['warning_as_error'] is True and
         plan['target_source_modified_for_audit'] is False and plan['actual_compile_acceptance_pending'] is False and
         plan['source_sha256'] == '__SOURCE_SHA__' and plan['source_bytes'] == 7569 and
         plan['object_sha256'] == '__OBJECT_SHA__' and plan['object_bytes'] == 132912 and
         plan['old_import_compiles'] == plan['old_proof_replays'] == 0,
         'One saved object, zero target compilations, one kernel replay and one fresh two-endpoint audit')
    original_binding = bind_original_compile(package, plan, evidence)
    workspace, parent_inventory, provenance = context(package, plan, evidence)
    need(not ROOT.exists() and not ROOT.is_symlink() and not STAGING.exists(),
         'Fresh hosted restoration; the closed original execution is never reopened')
    need(shutil.disk_usage(ROOT.parent).free >= 8 * 1024**3, 'Eight GiB reserved for exact restoration')
    ROOT.mkdir()
    STATE.mkdir(parents=True)
    dump(STATE / 'started.json', {
        'status': 'SAME_OBJECT_OFFICIAL_ONLY_RUNNING', 'hosted_plan_sha256': PLAN_SHA,
        'official_tuple': provenance['official_tuple'], 'original_compile_tuple': plan['original_compile_tuple'],
        'compile_helper_invocations': 0, 'official_helper_invocations': 0,
        'old_import_compiles': 0, 'old_proof_replays': 0})
    checked(package / 'restore_inputs.py', plan['restorer_sha256'])
    state['phase'] = 'EXACT_SAVED_OBJECT_AND_PRIOR_INPUT_RESTORATION'
    child([sys.executable, '-B', '-E', str(package / 'restore_inputs.py'), '--package', str(package)],
          STATE / 'restoration_driver.log', 1800, dict(os.environ))
    restored = load_json(STATE / 'restored_inputs.json')
    requirements = load_json(package / 'official_restoration_requirements.json', plan['requirements_sha256'])
    need(restored['status'] == 'EXACT_ORIGINAL_COMPILED_OBJECT_AND_PRIOR_PATHS_RESTORED' and
         restored['requirements_sha256'] == plan['requirements_sha256'] and
         restored['source_object_import_pairs'] == 40 and restored['original_protected_paths'] == 123 and
         restored['actual_compile_protected_paths'] == 124 and
         restored['compiled_target_restored_without_recompile'] is True and
         restored['p196_compilations'] == restored['p196_replays'] == 0 and
         len(requirements['destinations']) == requirements['required_paths'] == __RESTORED__ and
         restored['restored_files'] == {row['path']: row['sha256'] for row in requirements['destinations']},
         'All current restoration paths are exact saved bytes with no target compilation')
    materialization = load_json(package / 'original_stage_materialization.json',
                                plan['original_stage_materialization_sha256'])
    need(materialization['original_tuple'] == plan['original_compile_tuple'] and
         materialization['source_custody_commit'] == plan['original_custody_commit'] and
         materialization['stage'] == str(STAGING / GROUP / 'attempt_0001') and
         len(materialization['files']) == 6 and materialization['new_compiler_calls'] == 0,
         'Exactly the six saved original stage files; no stage reconstruction')
    for row in materialization['files']:
        source, destination = Path(row['source']), Path(row['destination'])
        need(source.is_relative_to(D / 'saved_compile_stage') and
             destination.parent == STAGING / GROUP / 'attempt_0001' and
             source.name == destination.name, 'Exact old stage destination and saved-byte source')
        copy_exact(source, destination, row['sha256'], row['bytes'])
    dump(STATE / 'stage_materialization.json', {
        'status': 'EXACT_ORIGINAL_STAGE_BYTES_MATERIALIZED_WITHOUT_EXECUTION',
        'original_compile_tuple': plan['original_compile_tuple'], 'files': materialization['files'],
        'compiler_calls': 0, 'checker_calls': 0, 'original_intake_calls': 0})
    inputs = load_json(D / 'harness/execution_inputs.json', plan['execution_inputs_sha256'])
    old = old_snapshot(inputs)
    inventory = load_json(D / 'harness/import_inventory.json', plan['inventory_sha256'])
    closure = installed_closure(inventory, TARGET, old)
    checked(TARGET, plan['source_sha256'], plan['source_bytes'])
    checked(TARGET.with_suffix('.olean'), plan['object_sha256'], plan['object_bytes'])
    report = load_json(OLDSTATE / 'compiled_only_report.json', plan['compiled_report_sha256'])
    closure[MODULE] = {'source': plan['source_sha256'], 'object': plan['object_sha256']}
    need(report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and
         report['complete_closure'] == closure and len(closure) == 41 and
         report['source_commit'] == plan['original_compile_tuple']['source_commit'] and
         report['run_id'] == plan['original_compile_tuple']['run_id'] and report['run_attempt'] == 1 and
         report['compile_receipt_sha256'] == plan['compile_receipt_sha256'] and
         report['object_sha256'] == plan['object_sha256'] and report['object_bytes'] == plan['object_bytes'] and
         report['official_replays'] == report['fresh_imported_axiom_audits'] == 0 and
         report['full_kernel_acceptance'] is False,
         'The accepted saved compiler tuple and complete 41-module closure remain unchanged')
    checked(package / 'official/run_same_object.py', plan['official_wrapper_sha256'])
    checked(package / 'official/replay_owned_module.py', plan['official_helper_sha256'])
    need(not (OD / 'official_gate').exists(), 'No prior new official attempt or hidden prepared result')
    state['phase'] = 'SAME_OBJECT_KERNEL_AND_FRESH_IMPORTED_AXIOM_AUDIT'
    state['official_helper_invocations'] = 1
    command = [sys.executable, '-B', '-E', str(package / 'official/run_same_object.py'),
               '--package', str(package), '--compile-report-sha256', plan['compiled_report_sha256']]
    child(command, STATE / 'official_wrapper.log', 180, sanitized_environment())
    official = load_json(STATE / 'official_report.json')
    need(official['status'] == 'PASS_ACTUAL_SAME_OBJECT_OFFICIAL_ONLY_REVIEW_PENDING' and
         official['module'] == MODULE and official['source_sha256'] == plan['source_sha256'] and
         official['source_bytes'] == plan['source_bytes'] and
         official['object_sha256'] == plan['object_sha256'] and official['object_bytes'] == plan['object_bytes'] and
         official['compile_receipt_sha256'] == plan['compile_receipt_sha256'] and
         official['compile_report_sha256'] == plan['compiled_report_sha256'] and
         official['original_compile_tuple'] == plan['original_compile_tuple'] and
         official['official_tuple'] == provenance['official_tuple'] and
         official['source_commit'] == provenance['official_tuple']['source_commit'] and
         official['run_id'] == provenance['official_tuple']['run_id'] and
         official['job_id'] == provenance['official_tuple']['job_id'] and official['run_attempt'] == 1 and
         official['new_target_compilations'] == 0 and official['historical_target_compilations'] == 1 and
         official['official_replays'] == official['fresh_imported_axiom_audits'] == 1 and
         official['fresh_endpoint_audits'] == 2 and official['endpoints'] == plan['endpoints'] and
         official['complete_closure'] == closure and
         official['protected_inputs_unchanged'] is True and
         official['protected_before'] == official['protected_after'] and
         len(official['protected_before']) == plan['prospective_official_protection_entries'] == __PROTECTIONS__ and
         official['source_recompile'] is False and
         official['accepted_import_compiles'] == official['accepted_import_replays'] == 0 and
         official['independent_actual_acceptance_pending'] is True and official['root_full_acceptance'] is False,
         'Only the new official stages completed; independent actual acceptance remains required')
    need(set(official['separate_stage_receipts']) == {'official_kernel_replay', 'imported_axiom_audit'},
         'Separate kernel and imported-axiom receipts are mandatory')
    for row in official['separate_stage_receipts'].values():
        checked(Path(row['path']), row['sha256'], row['bytes'])
    need(old_snapshot(inputs) == old and digest(OLDSTATE / 'compiled_only_report.json') == plan['compiled_report_sha256'],
         'Every original input and original compile report remains exact')
    dump(evidence / 'completion.json', {
        'status': 'ACTUAL_SAME_OBJECT_OFFICIAL_ONLY_COMPLETE_REVIEW_PENDING',
        'module': MODULE, 'official_tuple': provenance['official_tuple'],
        'original_compile_tuple': plan['original_compile_tuple'],
        'source_sha256': plan['source_sha256'], 'object_sha256': plan['object_sha256'],
        'compile_receipt_sha256': plan['compile_receipt_sha256'],
        'official_report_sha256': digest(STATE / 'official_report.json'),
        'compile_helper_invocations': 0, 'new_target_compilations': 0,
        'historical_target_compilations': 1, 'official_helper_invocations': 1,
        'official_replays': 1, 'fresh_imported_axiom_audits': 1, 'fresh_endpoint_audits': 2,
        'old_import_compiles': 0, 'old_proof_replays': 0, 'root_full_acceptance': False})
    state['phase'] = 'COMPLETE_PENDING_INDEPENDENT_ORIGINAL_ACCEPTANCE'

`;
  const old=oldRaw("run_first_compile.py");
  const oldBindings=old.slice(old.indexOf("    bindings = {"),old.indexOf("    for key, value in bindings.items():"));
  const oldValidation=old.slice(old.indexOf("def validate_receipt("),old.indexOf("def execute("));
  const oldExecute=old.slice(old.indexOf("def execute("),old.indexOf("def bounded_failure_locations("));
  const oldListing=old.slice(old.indexOf("    listing = api('actions/runs?head_sha="),old.indexOf("    dump(evidence / 'context.json'"));
  const newListing=[
    "    listing = api('actions/runs?head_sha=' + head + '&event=push&per_page=100', token)",
    "    need(type(listing['total_count']) is int and listing['total_count'] == len(listing['workflow_runs']) == 1,",
    "         'One complete unfiltered source push-run collection')",
    "    need(all(row['id'] == int(run_text) and row['head_sha'] == head and",
    "             row['path'] == plan['workflow_path'] and row['event'] == 'push'",
    "             for row in listing['workflow_runs']), 'No other run shares this official source')",
    "    jobs = api('actions/runs/' + run_text + '/jobs?filter=all&per_page=100', token)",
    "    need(type(jobs['total_count']) is int and jobs['total_count'] == len(jobs['jobs']) == 1,",
    "         'One complete current official job collection')",
    "    job = jobs['jobs'][0]",
    "    need(type(job['id']) is int and job['id'] > 0 and job['run_id'] == int(run_text) and",
    "         job['name'] == env.get('GITHUB_JOB') == plan['job_name'], 'Exact current official-only job')",
    "    official_tuple = {'source_commit': head, 'source_tree': commit['tree']['sha'],",
    "                      'operations_parent': dispatch['expected_parent'], 'run_id': int(run_text),",
    "                      'job_id': job['id'], 'run_attempt': 1, 'event': 'push',",
    "                      'branch': plan['branch'], 'workflow_path': plan['workflow_path']}",
    "    need(head != plan['original_compile_tuple']['source_commit'] and",
    "         int(run_text) != plan['original_compile_tuple']['run_id'], 'A distinct official-only execution')",
    "    observed = {'status': 'EXACT_REVIEWED_SAME_OBJECT_OFFICIAL_ONLY_CONTEXT', 'source_commit': commit,",
    "                'original_run': run, 'source_run_listing': listing, 'jobs': jobs, 'dispatch': dispatch,",
    "                'independent_review_sha256': digest(review_path), 'bindings': bindings,",
    "                'original_compile_tuple': plan['original_compile_tuple'], 'official_tuple': official_tuple,",
    "                'compiler_helper_invocations': 0, 'official_replays': 0}\n"
  ].join("\n");
  const gateSource=gate.replace("__ROOT_EXPECTED__",py(S.Root_consumer_fields)).replace("__PEER_EXPECTED__",py(S.peer_consumer_fields));
  const executeSource=execution.replace("__ENDPOINTS__",py(S.endpoints)).replaceAll("__RESTORED__",String(S.counts.restored_paths))
    .replace("__SOURCE_SHA__",S.source_pin.sha256).replace("__OBJECT_SHA__",S.original_object.sha256)
    .replace("__PROTECTIONS__",String(S.counts.official_protections));
  S.coordinator_template_pin=derive("run_first_official.py.template",[
    ['"""One new strict compile, then one same-object kernel replay and fresh two-endpoint audit."""',
     '"""Restore one accepted compiled object and perform only same-object kernel and fresh imported audit stages."""',1],
    ["STATE = D / 'hosted_first_compile'","OLDSTATE = D / 'hosted_first_compile'\nOD = ROOT / '"+C.runtime+"'\nSTATE = OD / 'hosted_official'",1],
    [D.plan_pin.sha256,"__P196_CURRENT_OFFICIAL_PLAN_SHA256__",1],
    ["'FIRST_NEW_TARGET_COMPILE_THEN_SAME_OBJECT_KERNEL_AND_FRESH_AXIOM_AUDIT'","'SAME_OBJECT_OFFICIAL_ONLY'",1],
    ["review['planned_new_target_compiles'] == 1","type(review['planned_new_target_compiles']) is int and review['planned_new_target_compiles'] == 0",1],
    ["Independent review covers exactly the three new stages","Independent review covers only the two new official stages",1],
    ["review['diagnostic_role_count'] == 37","review['diagnostic_role_count'] == 29",1],
    ["The new 37-role decoder","The new 29-role decoder",1],
    [oldBindings,bindings,1],
    ["'p196-hosted-native-seeded-edge-trace-source-manifest-v1'","'p196-hosted-native-seeded-edge-trace-same-object-official-only-source-manifest-v1'",1],
    [oldListing,newListing,1],
    [oldValidation,gateSource,1],
    [oldExecute,executeSource,1],
    ["Hosted new-target verification incomplete; original stages are retained without retry",
     "Hosted same-object official-only verification incomplete; original stages are retained without retry",1]
  ],{baseRaw:old,basePin:D.coordinator_pin,tag:"official_only_coordinator_template"});
  S.current_coordinator_bindings=S.dispatch_keys;
  check("new_coordinator_has_no_compiler_or_installer_dispatch",
    !raw("run_first_official.py.template").includes("child(plan['compiler_command']")&&
    !raw("run_first_official.py.template").includes("str(package / 'install_new_source.py')")&&
    !raw("run_first_official.py.template").includes("validate_receipt(")&&
    raw("run_first_official.py.template").includes("def bind_original_compile(")&&
    raw("run_first_official.py.template").includes("plan['planned_new_target_compiles'] == 0")&&
    raw("run_first_official.py.template").includes("official_tuple"),
    {template:S.coordinator_template_pin,target_compiler_dispatches:0,old_guard_invocations:0});
  S.completed_stages.push("E_current_official_only_coordinator_source");
  return S;
}