function(S,D,make,H) {
  const {clone,need,check,raw,oldRaw,alias,put,json,derive}=make(S,D,H),C=S.constants;
  const before="    checked(source, pin, size)\n"+
    "    target.parent.mkdir(parents=True, exist_ok=True)\n"+
    "    need(target.parent.resolve().is_relative_to(ROOT), 'Owned materialization destination')\n";
  const after="    checked(source, pin, size)\n"+
    "    stage = STAGING / GROUP / 'attempt_0001'\n"+
    "    need(target.parent == stage and target.name in\n"+
    "         {'compiler.log', 'started.json', 'receipt.json', 'mirrors.json', 'module.olean', 'source.lean.snapshot'} and\n"+
    "         source.parent == D / 'saved_compile_stage' and source.name == target.name,\n"+
    "         'Only the six exact saved original stage destinations may be materialized')\n"+
    "    target.parent.mkdir(parents=True, exist_ok=True)\n"+
    "    need(target.parent.resolve() == stage and source.parent.resolve().is_relative_to(ROOT),\n"+
    "         'Saved stage and owned byte source have exact non-symlink parents')\n";
  S.stage_copy_finding_pin=json("history/same_object_official_only_prepublication/stage_copy_destination_finding.json",{
    schema:"p196-source-only-consumer-destination-finding-v1",status:"CORRECTED_BEFORE_ANY_SUBJECT_EXECUTION",
    affected_source:S.coordinator_pin,original_guard:before,required_destination:C.old_stage,
    prior_guard_root:C.root,reason:"The inherited ROOT-only materializer rejected the now-required exact saved /tmp compiler-stage destinations.",
    correction:after,scope:"Only the six frozen stage basenames from the owned saved-byte directory",
    source_invocations:0,runtime_failures:0});
  const template=S.coordinator_template_pin,current=S.coordinator_pin;
  S.coordinator_template_pin=derive("run_first_official.py.template",[[before,after,1]],
    {baseRaw:S.bodies[template.git_blob],basePin:template,tag:"exact_original_stage_destination_template"});
  S.coordinator_pin=derive("run_first_official.py",[[before,after,1]],
    {baseRaw:S.bodies[current.git_blob],basePin:current,tag:"exact_original_stage_destination"});
  S.dispatch_bindings.coordinator_sha256=S.coordinator_pin.sha256;
  S.review_fields.coordinator_sha256=S.coordinator_pin.sha256;
  S.dispatch_contract.digest_bindings=S.dispatch_bindings;
  S.dispatch_pin=json("activation_dispatch_contract.json",S.dispatch_contract);
  S.consumer_fields_pin=json("metadata/same_object_official_only/current_consumer_fields.json",{
    schema:"p196-native-seeded-edge-trace-official-only-current-consumer-fields-v1",
    required_fields:S.review_fields,dynamic_fields:{reviewed_commit:"Exact current operations commit",
      source_manifest_sha256:"Exact final source_manifest.json; runtime-bound self-hash exclusion"},
    current_source_consumers:["run_first_official.py","official/run_same_object.py"],
    field_count:Object.keys(S.review_fields).length,original_compile_consumer_rows:S.compile_consumer_fields_pin});
  const budget=JSON.parse(raw("stdout_budget.json"));
  budget.maximum_chunk_records=Math.ceil(budget.maximum_total_bytes/budget.chunk_bytes)+budget.role_count-1;
  budget.maximum_chunk_records_rule="ceil(total-byte cap/chunk size) plus at most one partial chunk per remaining role";
  S.budget_pin=json("stdout_budget.json",budget);
  S.coverage=S.coverage.map(x=>x.category==="EXACT_CURRENT_PACKAGE_FILE"?{...x,identity:S.mapping[x.path]}:x);
  S.coverage_pin=json("metadata/same_object_official_only/current_consumer_path_coverage.json",{
    schema:"p196-exact-current-literal-package-consumer-coverage-v1",rows:S.coverage,
    every_package_consumer_has_exact_file_or_declared_current_output:true,
    manifest_self_identity:null,manifest_self_identity_rule:"Runtime-bound final manifest; never reuse the historical donor manifest pin.",
    dynamic_original_restoration_paths:S.restoration_pin,original_stage_paths:S.stage_copies_pin,
    symbolic_official_protection_paths:S.shape_pin,source_program_executions:0});
  const reviewNames=[...new Set([...raw("run_first_official.py").matchAll(/review\['([^']+)'\]/g),
    ...raw("official/run_same_object.py").matchAll(/review\['([^']+)'\]/g)].map(x=>x[1]))].sort();
  S.current_review_consumer_binding_rows=reviewNames.map(key=>({key,dynamic:key==="reviewed_commit"||key==="source_manifest_sha256",
    present:key==="reviewed_commit"||Object.prototype.hasOwnProperty.call(S.review_fields,key),
    expected:key==="reviewed_commit"?"CURRENT_OPERATIONS_COMMIT":S.review_fields[key]}));
  S.current_review_consumer_binding_pin=json("metadata/same_object_official_only/full_review_conjunct_bindings.json",{
    schema:"p196-official-only-current-full-review-conjunct-binding-v1",
    coordinator:S.coordinator_pin,wrapper:S.official_wrapper_pin,rows:S.current_review_consumer_binding_rows,
    prior_original_failure:"Only the old status literal failed among the 18 original primitive predicates; original failure retained.",
    current_original_compiler_tuple:C.original_tuple,new_target_compiles:0,
    target_compiler_or_wrapper_execution:0});
  check("new_current_review_conjunct_fields_complete",S.current_review_consumer_binding_rows.every(x=>x.present),
    {fields:reviewNames.length,receipt:S.current_review_consumer_binding_pin});
  check("new_exact_saved_stage_destinations_fit_narrow_guard",
    S.stage_copies.length===6&&S.stage_copies.every(x=>x.destination.startsWith(C.old_stage+"/")&&
      x.source.startsWith(C.root+"/"+C.old_runtime+"/saved_compile_stage/"))&&
    new Set(S.stage_copies.map(x=>x.destination.split("/").at(-1))).size===6,
    {finding:S.stage_copy_finding_pin,new_source:S.coordinator_pin,source_execution:0});
  S.completed_stages.push("H_narrow_stage_copy_guard_and_full_conjunct_fields");
  return S;
}