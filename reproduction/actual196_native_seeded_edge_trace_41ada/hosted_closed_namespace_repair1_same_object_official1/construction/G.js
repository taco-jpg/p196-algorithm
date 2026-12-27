function(S,D,make,H) {
  const {clone,need,check,raw,oldRaw,alias,put,json,derive}=make(S,D,H),C=S.constants;
  const previousAllowed="               ('run_first_compile.py', 'require_actual_dependencies.py',\n"+
    "                'reference/accepted_pool_compile/run_first_compile.py',\n"+
    "                'reference/accepted_pool_compile/require_actual_dependencies.py')}";
  const currentAllowed="               ('run_first_official.py', 'restore_inputs.py',\n"+
    "                'official/run_same_object.py', 'official/replay_owned_module.py')}";
  const oldTemplate=S.coordinator_template_pin,oldCoordinator=S.coordinator_pin;
  S.coordinator_template_pin=derive("run_first_official.py.template",[[previousAllowed,currentAllowed,1]],
    {baseRaw:S.bodies[oldTemplate.git_blob],basePin:oldTemplate,tag:"current_bounded_failure_source_locations_template"});
  S.coordinator_pin=derive("run_first_official.py",[[previousAllowed,currentAllowed,1]],
    {baseRaw:S.bodies[oldCoordinator.git_blob],basePin:oldCoordinator,tag:"current_bounded_failure_source_locations"});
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
  const oldIntake=JSON.parse(D.bodies[D.intake_pin.git_blob]);
  const intake=clone(oldIntake);
  intake.schema="p196-native-seeded-edge-trace-same-object-official-only-original-intake-v1";
  intake.status="NEW_OFFICIAL_ORIGINAL_UNBOUND_OLD_COMPILER_ORIGINAL_CLOSED";
  intake.decoder={...S.decoder_pin,function:C.decoder_function};
  intake.producer=S.producer_pin;intake.protocol=C.protocol;intake.role_count=29;intake.expected_success_exports=26;
  intake.branch=C.branch;intake.workflow_path=C.workflow;intake.package=C.prefix;
  intake.sequence=[
    "Independently accept the current official-only operations and 29-role decoder source before Root activation.",
    "Bind the genuine new official source/run/job/attempt; keep the accepted compiler tuple separately frozen.",
    "Root reserves and closes its sole new original log request, then hashes and durably saves whole raw bytes before protocol inspection.",
    "Independently bind the observed current workspace and all 29 role paths without decoding the payload.",
    "Only Root invokes the exact current decoder once and preserves every byte and record, including absence or failure.",
    "Independently audit same-object kernel and fresh ordered two-endpoint evidence; Root alone adopts actual FULL acceptance."];
  intake.previous_original_and_decoder_permanently_closed={
    original_compile_tuple:C.original_tuple,original_requests:1,decoder_invocations:1,archive_reads:0,
    Root_strict_acceptance:{commit:S.Root_compile_acceptance_commit,...S.Root_compile_acceptance_pin},
    full_kernel_acceptance:false,previous_failed_original:oldIntake.previous_original_and_decoder_permanently_closed};
  intake.target_source_compilations=0;intake.original_compile_binding=S.actual_compile_binding_pin;
  S.intake_pin=json("original_intake_contract.json",intake);
  S.budget_pin=json("stdout_budget.json",{
    schema:"p196-native-seeded-edge-trace-official-only-bounded-export-limits-v1",
    role_count:29,expected_success_exports:26,expected_success_absent_roles:S.stdout.expected_success_absent_roles,
    maximum_file_bytes:4194304,maximum_total_bytes:16777216,maximum_original_utf8_bytes:67108864,
    chunk_bytes:3072,maximum_chunk_records:5462,
    exact_known_original_roles:S.roles.filter(x=>x[0].startsWith("original_")).map(x=>x[0]),
    new_official_actual_sizes:null,source_only:true,no_current_success_claim:true,
    export_rule:"A missing, changed, refused or size-bound role is recorded honestly; Root may not infer a complete successful result.",
    original_log_requests:0,decoder_invocations:0,producer_invocations:0});
  alias("scope_and_acceptance_contract.json",S.scope_pin);
  S.readme_pin=put("README.md",
    "# NativeSeededEdgeTrace: saved-object official verification\n\n"+
    "This source-only packet restores the exact accepted 132,912-byte object from compiler run 52051090231 / job 160942058639 / attempt 1. It permits zero target compilations. The planned new proof stages are one same-object kernel replay and one fresh imported audit of the two ordered endpoints.\n\n"+
    "The original compiler receipt, 40 accepted imports, 41-module closure, 123 prior inputs and 124 compile protections remain exact. The new packet restores 142 paths from 132 unique content records and 102 checkout payloads. Its official protection map has 158 paths. Each proof step remains limited to 60 seconds and 8 GiB, with one Lean thread, stack 262144 KiB and fatal warnings.\n\n"+
    "The old compiler invocation and its failed wrapper attempt are permanently closed. The original wrapper never reached the kernel or imported audit. The current wrapper fixes the obsolete status literal and binds the original compiler tuple separately from the new official tuple.\n\n"+
    "Current entry points are workflow.yml.draft, run_first_official.py, restore_inputs.py, official/run_same_object.py, the unchanged official/replay_owned_module.py, print_retained_diagnostics.py and owned_decoder/decode_owned_original.js. The old run_first_compile.py, installer, compile harness, original requirements/index and old source guards are preserved as historical evidence and are not dispatched by this workflow.\n\n"+
    "Root exclusively owns activation and original intake. The new official tuple, logs, receipts and FULL acceptance remain unbound. The packet requires independent operations and decoder source review, then independent actual acceptance. P196 is unresolved.\n");
  const active=["run_first_official.py","restore_inputs.py","official/run_same_object.py","print_retained_diagnostics.py","owned_decoder/decode_owned_original.js","workflow.yml.draft"];
  const coverage=[];
  const activation=new Set(["dispatch.json","independent_hosted_review.json"]);
  for(const file of active.filter(x=>x.endsWith(".py"))) {
    const text=raw(file);
    for(const m of text.matchAll(/(?:\bpackage|\bself\.package)\s*\/\s*['"]([^'"]+)['"]/g)) {
      const path=m[1];let category,identity;
      if(path==="source_manifest.json"){category="CURRENT_MANIFEST_RUNTIME_BOUND_EXCLUDED_SELF_HASH";identity=null;}
      else if(activation.has(path)){category="ROOT_CANDIDATE_ACTIVATION_ADDITION";identity=null;}
      else if(path==="execution_evidence"||path.startsWith("execution_evidence/")){category="FUTURE_CURRENT_EXECUTION_EVIDENCE";identity=null;}
      else if(S.mapping[path]){category="EXACT_CURRENT_PACKAGE_FILE";identity=S.mapping[path];}
      else if(Object.keys(S.mapping).some(x=>x.startsWith(path+"/"))){category="EXACT_CURRENT_PACKAGE_DIRECTORY";identity={path,entries:Object.keys(S.mapping).filter(x=>x.startsWith(path+"/")).length};}
      else {category="MISSING_LITERAL_PACKAGE_INPUT";identity=null;}
      coverage.push({consumer:file,path,category,identity});
    }
  }
  S.coverage=coverage;
  S.coverage_pin=json("metadata/same_object_official_only/current_consumer_path_coverage.json",{
    schema:"p196-exact-current-literal-package-consumer-coverage-v1",rows:coverage,
    every_package_consumer_has_exact_file_or_declared_current_output:coverage.every(x=>x.category!=="MISSING_LITERAL_PACKAGE_INPUT"),
    manifest_self_identity:null,manifest_self_identity_rule:"Runtime-bound final manifest; never reuse the historical donor manifest pin.",
    dynamic_original_restoration_paths:S.restoration_pin,original_stage_paths:S.stage_copies_pin,
    symbolic_official_protection_paths:S.shape_pin,source_program_executions:0});
  check("new_literal_package_path_coverage",coverage.every(x=>x.category!=="MISSING_LITERAL_PACKAGE_INPUT"),
    {rows:coverage.length,current_manifest_self_hash_excluded:true,receipt:S.coverage_pin});
  S.completed_stages.push("G_current_intake_and_consumer_coverage");
  return S;
}