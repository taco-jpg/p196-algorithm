function(S,F,H,make) {
 const {check,json,derive,put,py,need}=make(S,F,H);
 need(S.completed_stages.at(-1)==="A_SOURCE_LAYOUT_AND_ACCEPTED_API_BOUND_PENDING_DIRECT_FULL","Material source layout required");
 S.constructor_data_invocations++;
 S.workflow_pin=derive("workflow.yml.draft",S.naming_pairs,{tag:"workflow"});
 S.producer_pin=derive("print_retained_diagnostics.py",S.naming_pairs,{tag:"diagnostic_producer"});
 S.decoder_pin=derive("owned_decoder/decode_owned_original.js",S.naming_pairs,{tag:"owned_decoder"});
 const recipe=JSON.parse(S.bodies[S.input_pins["review_request.json"].git_blob]);
 const clause="    api = pinned(package, SOURCE_API)\n"+
  "    for key, expected in "+py(recipe.required_review_fields)+".items():\n"+
  "        need(key in api and type(api[key]) is type(expected) and api[key] == expected,\n"+
  "             'Exact source-freeze field from the genuine independent Root review')\n"+
  "    need(api['reviewed_commit'] == SOURCE_COMMIT and api['module'] == MODULE and\n"+
  "         api['endpoints'] == ENDPOINTS == plan['endpoints'] and\n"+
  "         api['current_source_comparisons'] == 22 and api['current_comparisons_all_pass'] is True and\n"+
  "         api['semantic_obligations'] == 10 and api['unresolved_findings'] == [] and\n"+
  "         api['all_38_inherited_dependency_rows_exact'] is True and\n"+
  "         api['source_only'] is True and api['actual_object'] is None and\n"+
  "         api['full_kernel_acceptance'] is False and api['P196'] == 'UNRESOLVED',\n"+
  "         'Current two-endpoint source review; its 38 plus one pending inventory is historical source-freeze evidence')\n"+
  "    root_api = pinned(package, ROOT_API)\n"+
  "    need(root_api == api and SOURCE_API_COMMIT == ROOT_API_COMMIT and\n"+
  "         {key:ROOT_API[key] for key in ['bytes','sha256','git_blob']} ==\n"+
  "         {key:SOURCE_API[key] for key in ['bytes','sha256','git_blob']} and\n"+
  "         plan['source_Root_API_review_sha256'] == ROOT_API['sha256'] and\n"+
  "         plan['source_API_Root_review']['commit'] == ROOT_API_COMMIT,\n"+
  "         'Two exact custody aliases of one independent Root source review; no separate adoption is claimed')\n";
 S.guard_API_clause_pin=put("metadata/sample_facts_constructor/guard_API_clause.py.inert",clause);
 S.source_review_schema_pin=json("metadata/sample_facts_source_API_consumer_schema.json",{
  schema:"p196-sample-facts-actual-Root-source-API-consumer-schema-v1",
  current_source_API_commit:S.constants.source_API_commit,source_API:S.api_pin,Root_review_alias:S.Root_API_pin,
  distinct_current_source_reviews:1,root_independent_review_is_same_record:true,separate_Root_adoption_claimed:false,
  required_frozen_fields:recipe.required_review_fields,
  current_source_freeze_accepted_imports:38,current_source_freeze_pending_imports:1,
  operations_must_separately_bind_future_actual_SampleUnit_FULL:true,actual_direct_FULL:null,
  active_guard_clause_source:S.guard_API_clause_pin,source_only:true,subject_execution:0});
 check("new_workflow_producer_decoder_names_are_distinct",S.constants.branch!==JSON.parse(F.bodies[F.mapping["plan.json"].git_blob]).branch&&
  S.bodies[S.workflow_pin.git_blob].includes(S.constants.branch)&&
  S.bodies[S.producer_pin.git_blob].includes("NATIVE_SAMPLE_FACTS_CERTIFICATE")&&
  S.bodies[S.decoder_pin.git_blob].includes("NativeSampleFactsCertificate"),
  {workflow:S.workflow_pin,producer:S.producer_pin,decoder:S.decoder_pin,old_comparisons_replayed:0});
 S.completed_stages.push("A1_COUNT_INDEPENDENT_SOURCE_DERIVATIVES_PENDING_DIRECT_FULL");
 return S;
}