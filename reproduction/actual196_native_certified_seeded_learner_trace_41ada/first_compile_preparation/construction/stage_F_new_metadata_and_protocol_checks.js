function finishCertifiedPreparationMetadata(load,store,H){
 const U=Function(load("CST:constructorHelper"))()(load,store,H),{C,put,check,need}=U,plan=load("CST:inertPlan"),pins=load("CST:newPins");
 const compileContract={
  schema:"p196-native-certified-seeded-learner-trace-new-compile-contract-preparation-v1",
  status:"INERT_REVIEWED_SOURCE_TWO_FULL_DEPENDENCIES_PENDING",module:C.module,module_count:1,endpoint_count:1,endpoints:C.endpoints,
  source_boundary_commit:C.source_commit,source_reviewed_request_commit:C.source_request_commit,source_bytes:plan.source_bytes,source_sha256:plan.source_sha256,source_git_blob:plan.source_git_blob,
  source_review_sha256:plan.source_api_review_sha256,source_review_status:"PASS_NATIVE_CERTIFIED_SEEDED_LEARNER_TRACE_SOURCE_API",source_Root_API_review_sha256:plan.source_Root_API_review_sha256,
  accepted_dependencies:42,required_dependencies:44,pending_full_dependencies:2,target_closure:45,direct_full_acceptance_pending:true,source_api_review_pending:false,
  protected_paths:null,prospective_compile_protection_entries:null,requirements_sha256:null,accepted_import_receipt_sha256:null,execution_inputs_sha256:null,harness_sha256:null,inventory_sha256:null,endpoint_plan_sha256:plan.endpoint_plan_sha256,
  compiler_timeout_seconds:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,
  target_axiom_print_commands:0,target_source_modified_for_audit:false,subsequent_same_object_kernel_calls:1,subsequent_fresh_imported_axiom_invocations:1,subsequent_fresh_imported_endpoint_count:1,
  source_only:true,execution_authorized:false,compiler_calls:0,checker_calls:0,old_import_compiles:0,old_import_replays:0,actual_object:null
 };
 const contractPin=put("metadata/inert_compile_contract.json",compileContract);
 const fileSlots=[
 {path:C.name+".lean.txt",pin:load("CST:pin:source"),template:null},
 {path:"independent_source_API_review.json",pin:load("CST:pin:peer_API"),template:null},
 {path:"first_compile_contract.json",pin:null,template:contractPin},
 {path:"harness/compile_new_module.py",pin:null,template:pins["templates/compile_source/harness/compile_new_module.py"]},
 {path:"harness/execution_inputs.json",pin:null,template:null},
 {path:"harness/import_inventory.json",pin:null,template:pins["metadata/prospective_import_inventory.json"]},
 {path:"harness/endpoint_plan.json",pin:pins["metadata/endpoint_plan.json"],template:null}
 ];
 put("metadata/final_compile_file_slots.json",{schema:"p196-certified-final-compile-file-slots-v1",exact_required_paths:fileSlots.map(x=>x.path),files:fileSlots,final_file_count:7,ready_for_execution:false});
 const tokens={};for(const [path,p]of Object.entries(pins)){if(!path.startsWith("templates/")||(!path.endsWith(".py")&&!path.endsWith(".js")))continue;const raw=load("CST:new:"+path);for(const match of raw.matchAll(/__CST_[A-Z0-9_]+__/g)){(tokens[match[0]]??=[]).push({path,offset:match.index});}}
 const finalization={
  schema:"p196-certified-exact-finalization-obligations-v1",status:"SOURCE_PREPARATION_ONLY_NO_FINAL_BINDING_INVOCATION",
  pending_modules:load("CST:inventory").pending_modules,unresolved_restoration_slots:load("CST:restorationLayout").unresolved_pin_slots,
  tokens,token_names:Object.keys(tokens).sort(),compile_file_slots:fileSlots,final_plan:null,final_operations_commit:null,actual_execution_tuple:null,
  requirements:[
   "Bind the two genuine Root FULL records and their exact actual source/object/ordered endpoint evidence. Retain the current 42 accepted rows and every inherited donor destination, locator and checkout identity.",
   "Use actual schema selectors from those immutable records; do not infer absent fields or change the historical source/API count of 42 plus two pending.",
   "Render the complete 44-pair inventory, 88-path accepted import receipt, exact additions and requirements. Derive final counts, unique payloads, all byte sums/maxima and checkout tree from those exact final bytes.",
   "Render execution_inputs from the final complete protection map. Update every harness receipt/fixture digest and every installer contract digest after changes.",
   "Resolve every placeholder and inert entrypoint blocker by explicit reversible source edits in a new independently reviewed packet. No preparation script may authorize that execution itself.",
   "Propagate final harness, installer, restorer, guard, wrapper, contract, producer, workflow and plan pins in dependency order. Re-extract all 32 current named dispatch selectors from the final coordinator.",
   "Confirm exact provider/repository/branch/workflow/source-parent/one-run/one-job/attempt gates; preserve no-retry and resource controls.",
   "Ensure both required bootstrap helpers are physically present at consumed paths. Check all consumed paths against the final manifest, including all seven compile files.",
   "Check the executable count, total, maximum, status, source size, origin and current descriptor predicates against the final current metadata without invoking a subject.",
   "Retain the unchanged 3436-byte target with no added axiom commands. The only audit query is the fresh import of its produced object and one ordered endpoint.",
   "Publish final operations and source-only decoder requests, obtain independent reviews, and publish a later metadata-only decoder-to-operations binding without a self-hash cycle.",
   "Root alone may activate and later acquire the original once. Actual workspace/raw-log binding precedes the sole frozen decoder invocation. All actual stage receipts require separate independent review."
  ],
  source_or_subject_calls:0,accepted_validator_replays:0,activation_authorized:false,Root_owns_execution:true
 };
 const obligationsPin=put("FINALIZATION.md",
 "# Certified first-compile preparation\n\nThis packet is inert source preparation. It does not contain an executable final plan or an activation request.\n\nThe unchanged 3,436-byte target has one public endpoint. The exact dependency graph contains 44 imported modules and a 45-module target closure. Forty-two imports have genuine FULL evidence. NativeSeededEdgeTrace and NativeSeededLearnerTrace remain explicit pending FULL dependencies.\n\nThe accepted SampleFacts donor has 126 protected destinations, 122 payload locators and 92 checkout entries. All donor paths and raw evidence are retained. The proposed additive layout has 147 named destination slots; five exact-byte slots remain unresolved. Final requirements, payload counts, checkout totals, maxima, tree and protection counts remain null.\n\nNine source derivatives and the unchanged official helper are prepared. Target compilation, same-object kernel checking and a fresh one-endpoint imported-axiom query each have a future budget of one. Limits remain 60 seconds per stage, 8 GiB address space, one Lean thread, stack 262144 KiB and warnings as errors. No accepted dependency is compiled again.\n\n"+finalization.requirements.map((s,i)=>(i+1)+". "+s).join("\n\n")+"\n\nNo compiler, kernel, subject, fixture, decoder, original-log request, artifact acquisition or reference mutation occurred in this preparation. P196 remains unresolved.\n",true);
 put("metadata/finalization_obligations.json",finalization);
 const decoder=load("CST:new:templates/owned_decoder/decode_owned_original.js"),oldDecoder=load("CST:raw:donor/owned_decoder/decode_owned_original.js");
 const helpers=[["sha256Bytes","function sha256Bytes","function decodeNative"],["encode","  function encode","  function decode("],["decode","  function decode(","  const ROOT="],["sameObject","  function sameObject","  function header"],["header","  function header","  const files="]];
 const helperRows=[];
 for(const [name,a,b]of helpers){const x=oldDecoder.indexOf(a),y=oldDecoder.indexOf(b,x+1),xx=decoder.indexOf(a),yy=decoder.indexOf(b,xx+1);need(x>=0&&y>x&&xx>=0&&yy>xx,"Exact helper delimiters");const oldBody=oldDecoder.slice(x,y),newBody=decoder.slice(xx,yy);check("F unchanged decoder helper "+name,oldBody===newBody,H.pinText(newBody),H.pinText(oldBody));helperRows.push({name,parent_offset:x,current_offset:xx,...H.pinText(newBody)});}
 const capStart=oldDecoder.indexOf("  const MAX_ORIGINAL_LOG_UTF8_BYTES"),capEnd=oldDecoder.indexOf("  const alphabet=",capStart),cap=oldDecoder.slice(capStart,capEnd);
 check("F exact whole UTF8 preparse cap",decoder.includes(cap),H.pinText(cap),H.pinText(cap));
 const roles=JSON.parse(load("CST:new:templates/owned_decoder/binding_contract.json")).roles,producer=load("CST:new:templates/print_retained_diagnostics.py");
 const productionRoles=[...producer.matchAll(/^\s*\('([a-z0-9_]+)', /gm)].map(x=>x[1]);
 check("F exact producer and decoder 37-role order",JSON.stringify(productionRoles)===JSON.stringify(roles.map(x=>x.role)),productionRoles,roles.map(x=>x.role));
 check("F sorted-key metadata and key-independent decoder selector",producer.includes("sort_keys=True")&&decoder.includes("if(!line.includes('\"kind\":\"OWNED_'))continue;"),true,true);
 check("F true future success roles and failure absences",roles.length===37&&JSON.parse(load("CST:new:templates/original_intake_contract.json")).expected_success_exports===34,roles.length,37);
 const protocols=put("metadata/protocol_source_preservation.json",{schema:"p196-certified-new-protocol-source-preservation-v1",parent_decoder:load("CST:pin:donor/owned_decoder/decode_owned_original.js"),current_decoder:pins["templates/owned_decoder/decode_owned_original.js"],helpers:helperRows,whole_UTF8_preparse_gate:H.pinText(cap),roles,maximum_original_UTF8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,source_inspection_only:true,decoder_or_fixture_invocations:0});
 const tokenChecks={no_final_plan:plan.actual_source_commit===null&&plan.protected_paths===null&&plan.checkout_payload_tree===null,two_pending:plan.pending_full_dependencies===2,one_endpoint:plan.endpoint_count===1&&plan.planned_fresh_endpoint_count===1,strict_limits:plan.first_timeout_seconds===60&&plan.official_timeout_per_step===60&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144&&plan.warning_as_error===true,no_actuals:Object.keys(plan).filter(k=>k.startsWith("actual_")).every(k=>plan[k]===null)};
 for(const [name,ok]of Object.entries(tokenChecks))check("F preparation state "+name,ok,ok,true);
 const allRecords=load("CST:newChecks"),failures=allRecords.filter(x=>!x.pass);
 need(failures.length===1&&failures[0].id==="C strict stage resource literals retained","Only preserved resolved metadata selector failure");
 const result={schema:"p196-certified-new-source-data-preparation-result-v1",status:"PASS_NEW_SOURCE_AND_DATA_PREPARATION_ONLY_FINAL_BINDING_PENDING",successful_comparisons:allRecords.filter(x=>x.pass).length,retained_resolved_author_selector_failures:failures.length,current_unresolved_source_findings:0,pending_execution_gates:2,accepted_old_validators_replayed:0,subject_calls:0,compiler_calls:0,kernel_calls:0,decoder_calls:0,fixture_calls:0,original_requests:0,ref_mutations:0,records:allRecords};
 const resultPin=put("validation/new_preparation_comparisons.json",result);
 return {compile_contract:contractPin,finalization:obligationsPin,protocol:protocols,result:resultPin,records:allRecords.length,successful:result.successful_comparisons,resolved_metadata_failures:1,template_tokens:Object.keys(tokens).length};
}
return finishCertifiedPreparationMetadata;
