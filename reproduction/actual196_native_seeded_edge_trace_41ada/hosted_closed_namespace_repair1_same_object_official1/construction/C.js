function(S,D,make,H) {
  const {clone,need,check,raw,oldRaw,alias,put,json,derive}=make(S,D,H),C=S.constants;
  const extra=[
    ["package / 'actual_compile_binding.json'","$GITHUB_WORKSPACE/"+C.prefix+"/actual_compile_binding.json"],
    ["package / 'original_compile_acceptance/Root_strict_acceptance.json'","$GITHUB_WORKSPACE/"+C.prefix+"/original_compile_acceptance/Root_strict_acceptance.json"],
    ["package / 'original_compile_acceptance/independent_review.json'","$GITHUB_WORKSPACE/"+C.prefix+"/original_compile_acceptance/independent_review.json"],
    ["package / 'execution_evidence/context.json'","$GITHUB_WORKSPACE/"+C.prefix+"/execution_evidence/context.json"],
    ["package / 'execution_evidence/actual_compile_acceptance.json'","$GITHUB_WORKSPACE/"+C.prefix+"/execution_evidence/actual_compile_acceptance.json"],
    ["package / 'original_stage_materialization.json'","$GITHUB_WORKSPACE/"+C.prefix+"/original_stage_materialization.json"],
    ["package / 'official_restoration_requirements.json'","$GITHUB_WORKSPACE/"+C.prefix+"/official_restoration_requirements.json"],
    ["package / 'official_checkout_payload_index.json'","$GITHUB_WORKSPACE/"+C.prefix+"/official_checkout_payload_index.json"],
    ["package / 'run_first_official.py'","$GITHUB_WORKSPACE/"+C.prefix+"/run_first_official.py"],
    ["package / 'restore_inputs.py'","$GITHUB_WORKSPACE/"+C.prefix+"/restore_inputs.py"],
    ["OUT / 'restored_inputs.json'",C.root+"/"+C.runtime+"/hosted_official/restored_inputs.json"],
    ["OUT / 'stage_materialization.json'",C.root+"/"+C.runtime+"/hosted_official/stage_materialization.json"]
  ];
  S.shape=clone(D.shape);
  S.shape.schema="p196-native-seeded-edge-trace-same-object-official-only-protection-shape-v1";
  S.shape.original_compile_protection_count=124;
  S.shape.newly_bound_paths=S.shape.newly_bound_paths.map(x=>({...x,path:x.path.replace(C.donor_prefix,C.prefix),
    origin:"Exact saved original compile evidence or current immutable official-only source/activation evidence."}));
  S.shape.newly_bound_paths.push(...extra.map(x=>({path:x[1],actual_sha256:null,actual_bytes:null,
    origin:"Current original-compile acceptance and separate official-only execution binding, hashed before new proof stages."})));
  S.shape.newly_bound_count=S.shape.newly_bound_paths.length;
  S.shape.expected_complete_count=S.shape.original_fixed_files.length+S.shape.newly_bound_paths.length;
  S.shape.planned_new_target_compiles=0;
  S.counts.official_protections=S.shape.expected_complete_count;
  S.shape_pin=json("expected_official_protection_shape.json",S.shape);
  S.counts_pin=json("metadata/same_object_official_only/derived_counts.json",S.counts);
  const originalTupleGate=[
    "    original = load(package / 'actual_compile_binding.json', plan['actual_compile_binding_sha256'])",
    "    context = load(package / 'execution_evidence/context.json')",
    "    original_tuple = original['original_compile_tuple']",
    "    official_tuple = context['official_tuple']",
    "    need(original['status'] == 'BOUND_ACCEPTED_ORIGINAL_COMPILE_TO_DISTINCT_SAME_OBJECT_OFFICIAL_ONLY' and",
    "         original['actual_compile_acceptance_pending'] is False and",
    "         original_tuple == plan['original_compile_tuple'] and",
    "         report['source_commit'] == original_tuple['source_commit'] and",
    "         report['run_id'] == original_tuple['run_id'] and report['run_attempt'] == original_tuple['run_attempt'] == 1 and",
    "         original['source']['sha256'] == SOURCE_SHA and original['source']['bytes'] == SOURCE_BYTES and",
    "         original['object']['sha256'] == report['object_sha256'] == plan['object_sha256'] and",
    "         original['object']['bytes'] == report['object_bytes'] == plan['object_bytes'] and",
    "         args.compile_report_sha256 == original['compiled_only_report']['sha256'] == plan['compiled_report_sha256'] and",
    "         report['compile_receipt_sha256'] == original['compiler_receipt']['sha256'] == plan['compile_receipt_sha256'],",
    "         'The exact accepted old compiler tuple remains separate from this official invocation')",
    "    need(official_tuple['source_commit'] == os.environ['GITHUB_SHA'] and",
    "         official_tuple['run_id'] == int(os.environ['GITHUB_RUN_ID']) and official_tuple['run_attempt'] == 1 and",
    "         type(official_tuple['job_id']) is int and official_tuple['job_id'] > 0 and",
    "         official_tuple['source_commit'] != original_tuple['source_commit'] and",
    "         official_tuple['run_id'] != original_tuple['run_id'] and",
    "         official_tuple['branch'] == plan['branch'] and official_tuple['workflow_path'] == plan['workflow_path'],",
    "         'A distinct genuine official-only provider tuple with zero target compilation')"
  ].join("\n");
  const oldTupleGate="    need(report['source_commit'] == os.environ['GITHUB_SHA'] and\n"+
    "         report['run_id'] == int(os.environ['GITHUB_RUN_ID']) and report['run_attempt'] == 1,\n"+
    "         'Actual compile report belongs to the same original invocation')";
  const fullAddedReview="         review['module'] == MODULE and review['source_sha256'] == SOURCE_SHA and\n"+
    "         review['object_sha256'] == plan['object_sha256'] and review['object_bytes'] == plan['object_bytes'] and\n"+
    "         review['original_compile_tuple'] == plan['original_compile_tuple'] and\n"+
    "         review['compile_receipt_sha256'] == plan['compile_receipt_sha256'] and\n"+
    "         review['compiled_report_sha256'] == plan['compiled_report_sha256'] and\n"+
    "         review['actual_compile_binding_sha256'] == plan['actual_compile_binding_sha256'] and\n"+
    "         review['actual_compile_acceptance_pending'] is False and";
  const pairs=[
    ['"""Check the just-produced immutable object once and audit two endpoints by a fresh import."""',
     '"""Verify the exact saved compiled object once and audit two endpoints; never compile the target."""',1],
    ["G = D / 'official_gate'","OD = ROOT / '"+C.runtime+"'\nOUT = OD / 'hosted_official'\nG = OD / 'official_gate'",1],
    ["        package / 'official/replay_owned_module.py']",
     "        package / 'official/replay_owned_module.py',\n        "+extra.map(x=>x[0]).join(",\n        ")+"]",1],
    ["'PASS_NATIVE_SEEDED_EDGE_TRACE_HOSTED_FIRST_COMPILE_AND_OFFICIAL_PACKET'","'"+C.required_review_status+"'",1],
    ["         review['module'] == MODULE and review['source_sha256'] == SOURCE_SHA and",fullAddedReview,1],
    ["review['planned_new_target_compiles'] == 1","review['planned_new_target_compiles'] == 0",1],
    ["         plan['official_timeout_per_step'] == 60,",
     "         plan['official_timeout_per_step'] == 60 and\n"+
     "         plan['planned_new_target_compiles'] == plan['hosted_target_compile_limit'] == 0 and\n"+
     "         plan['dispatch_mode'] == 'SAME_OBJECT_OFFICIAL_ONLY' and\n"+
     "         plan['address_space_limit_bytes'] == 8589934592 and plan['lean_threads'] == 1 and\n"+
     "         plan['stack_kib'] == 262144 and plan['warning_as_error'] is True,",1],
    [oldTupleGate,originalTupleGate,1],
    ["len(before) == 146 and plan['prospective_official_protection_entries'] == 146",
     "len(before) == "+S.counts.official_protections+" and plan['prospective_official_protection_entries'] == "+S.counts.official_protections,1],
    ["Exact 123 prior and 23 current original/source verification protections",
     "Exact 123 prior and "+S.shape.newly_bound_count+" saved/current verification protections",1],
    ["'status': 'Genuine first compile bound; first official stages not yet invoked'",
     "'status': 'Accepted saved compile bound; new official-only stages not yet invoked'",1],
    ["'source_commit': report['source_commit'], 'run_id': report['run_id'], 'attempt': 1,",
     "'source_commit': official_tuple['source_commit'], 'run_id': official_tuple['run_id'], 'attempt': 1,\n"+
     "               'job_id': official_tuple['job_id'], 'original_compile_tuple': original_tuple,\n"+
     "               'official_tuple': official_tuple, 'new_target_compilations': 0,",1],
    ["'original_compile_receipt_sha256': binding['compile_receipt_sha256'],",
     "'original_compile_receipt_sha256': binding['compile_receipt_sha256'],\n"+
     "               'original_compile_tuple': binding['original_compile_tuple'],\n"+
     "               'official_tuple': binding['official_tuple'], 'new_target_compilations': 0,",1],
    ["'finite_label_first_official_helper'","'seeded_edge_trace_same_object_official_only_helper'",1],
    ["                  'official_helper_invocations': 1}",
     "                  'official_helper_invocations': 1, 'new_target_compilations': 0,\n"+
     "                  'original_compile_tuple': original_tuple, 'official_tuple': official_tuple}",1],
    ["write(STATE / 'official_report.json'","write(OUT / 'official_report.json'",1],
    ["'p196-native-seeded-edge-trace-first-compile-official-report-v1'","'p196-native-seeded-edge-trace-same-object-official-only-report-v1'",1],
    ["'PASS_ACTUAL_FIRST_COMPILE_SAME_OBJECT_KERNEL_AND_FRESH_AUDIT_REVIEW_PENDING'","'PASS_ACTUAL_SAME_OBJECT_OFFICIAL_ONLY_REVIEW_PENDING'",1],
    ["'source_commit': report['source_commit'], 'run_id': report['run_id'], 'run_attempt': 1,",
     "'source_commit': official_tuple['source_commit'], 'run_id': official_tuple['run_id'], 'run_attempt': 1,\n"+
     "            'job_id': official_tuple['job_id'], 'original_compile_tuple': original_tuple,\n"+
     "            'official_tuple': official_tuple, 'historical_target_compilations': 1,",1],
    ["'protected_inputs_unchanged': True, 'new_target_compilations': 1, 'official_replays': 1,",
     "'protected_inputs_unchanged': True, 'new_target_compilations': 0, 'official_replays': 1,",1]
  ];
  S.official_wrapper_pin=derive("official/run_same_object.py",pairs,{tag:"same_object_wrapper"});
  S.official_helper_pin=alias("official/replay_owned_module.py",D.official_helper_pin);
  S.wrapper_extra_protections=extra;
  check("new_official_protection_union_exact",
    S.shape.original_fixed_files.length===123&&S.shape.newly_bound_paths.length===35&&
    new Set([...S.shape.original_fixed_files,...S.shape.newly_bound_paths].map(x=>x.path)).size===158,
    {original:123,old_compile:124,new_bound:35,total:158});
  check("new_wrapper_zero_compile_and_separate_tuples",
    raw("official/run_same_object.py").includes(C.required_review_status)&&
    !raw("official/run_same_object.py").includes("'PASS_NATIVE_SEEDED_EDGE_TRACE_HOSTED_FIRST_COMPILE_AND_OFFICIAL_PACKET'")&&
    raw("official/run_same_object.py").includes("review['planned_new_target_compiles'] == 0")&&
    raw("official/run_same_object.py").includes("official_tuple['run_id'] != original_tuple['run_id']")&&
    raw("official/run_same_object.py").includes("'historical_target_compilations': 1")&&
    raw("official/run_same_object.py").includes("'new_target_compilations': 0"),
    {required_status:C.required_review_status,unchanged_helper:D.official_helper_pin,wrapper_executions:0});
  S.completed_stages.push("C_official_wrapper_tuple_and_status_correction");
  return S;
}