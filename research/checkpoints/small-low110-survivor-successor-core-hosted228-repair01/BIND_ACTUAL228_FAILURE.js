function bindActual228Failure(pending,A,raw,H,exactJsonDelta){
 const j=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),fp=s=>H.fingerprint(s),f={...pending};
 const changed=["failure228/FAILED_RUN_OBSERVATION.json","CURRENT_ACCOUNTING_OBSERVATION.json","PRESERVED_HISTORY.json","ROOT_CURRENT_ACTOR_REQUIREMENT.json","ACTIVATION.TEMPLATE.json","ACTIVATION_REQUIREMENTS.json","INPUT_BINDINGS.json","EXACT_CONTROLLER_DELTA.json","AUTHOR_CURRENT_DELTA_REPORT.json","AUTHOR_CONTROL_ASSESSMENTS.json","DATA_INPUT_RECIPE.json","README.md","VERIFY228R1_CURRENT_DELTA.js"];
 const map={};
 for(const [path,s] of Object.entries(pending)){
  const retained=changed.includes(path)?"reference/pending228r1/"+path:path;
  if(retained!==path){f[retained]=s;delete f[path];}
  map[path]={retained_path:retained,...fp(s)};
 }
 f["failure228/ROOT_FAILED_NATIVE_INTAKE.json"]=raw.intake;
 f["failure228/LEAN_VERIFICATION.redacted.json"]=raw.receipt;
 f["failure228/compile.log"]=raw.log;
 f["LATE_ACTUAL228_BINDING.json"]=j(A);
 const oldFailure=JSON.parse(pending["failure228/FAILED_RUN_OBSERVATION.json"]),failure=clone(oldFailure);
 failure.status="ACTUAL_FAILED_SOURCE_COMPILE_ONLY_FULL_RECEIPT_BOUND_UNADMITTED";
 failure.original_raw_log=A.log;failure.complete_native_receipt=A.receipt;
 failure.complete_receipt_kind="ROOT_AUTHENTICATED_FULL_REDACTED_PUBLIC_RECEIPT";
 failure.actual_whole_wrapper_seconds=A.cost.actual_whole_wrapper_seconds;
 failure.actual_failed_publication=A.publication;failure.Root_intake=A.intake;
 failure.pending_recovery_status="RESOLVED_BY_ACTUAL_DATA228_PUBLICATION_90d8a025";
 failure.cost_unknown_not_zero=false;failure.actual_cost_positive_retained_once=true;
 failure.actual_prior_known_lower_bound_seconds=A.cost.prior_known_lower_bound_seconds;
 failure.actual_new_known_lower_bound_seconds=A.cost.new_known_lower_bound_seconds;
 failure.original_charge_scope=A.cost.original_charge_scope;
 failure.DATA_transport_seconds_separate=A.cost.DATA_transport_seconds_separate;
 failure.full_raw_log_recovered_without_reconstruction=true;
 failure.original_hook_excerpt_qualification_retained=true;
 failure.native_admission=false;failure.raw_native_receipt_parsed_or_reserialized=false;
 f["failure228/FAILED_RUN_OBSERVATION.json"]=j(failure);
 const oldObservation=JSON.parse(pending["CURRENT_ACCOUNTING_OBSERVATION.json"]);
 const observation={schema:"p196-228r1-actual-failed228-cost-bound-observation-v1",status:"ROOT_CLOSED_FAILED228_RECEIPT_AND_UNIQUE_COST_BOUND_FRESH_ACTIVATION_PENDING",
 known_lower_bound_seconds:A.cost.new_known_lower_bound_seconds,exact_total_seconds:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED",
 fresh_activation_ledger:null,prior_known_lower_bound_seconds:A.cost.prior_known_lower_bound_seconds,actual228_whole_wrapper_charge_once:A.cost.actual_whole_wrapper_seconds,
 failed_leaf_seconds_included_not_added:A.cost.failed_leaf_seconds_included_not_added,actual_failed_event:failure,Root_intake:A.intake,actual_failure_publication:A.publication,
 DATA_transport_seconds_separate:A.cost.DATA_transport_seconds_separate,optional_transport_not_zero_claimed:true,raw_native_receipts_JS_parsed_or_reserialized:false,
 subsequent_native_receipts_must_be_bound_by_Root:true,retained_earlier_observation:oldObservation,
 qualification:"Root closed original228 with63.810028137 whole-wrapper seconds, counted once in5617.1150358809926. The36.694869217 failed leaf is included, not added again. DATA transport2.005219636 is separately recorded. This is an observed lower bound, not a fresh activation or exact total. All prior history and70705 UNQUANTIFIED remain; Root must bind every later actual event before launch."};
 f["CURRENT_ACCOUNTING_OBSERVATION.json"]=j(observation);
 const event={kind:"original228_actual_failed_compile_full_receipt_and_unique_charge",...failure,already_included_in_known_lower_bound:true,charge_must_not_be_added_again:true,supersedes_pending_observation_only:true};
 const hist=JSON.parse(pending["PRESERVED_HISTORY.json"]);hist.events.push(event);hist.latest_observation=observation;
 hist.actual228_closed_failure=event;hist.current228r1_scope.late_actual228_binding=A;
 f["PRESERVED_HISTORY.json"]=j(hist);
 const actor=JSON.parse(pending["ROOT_CURRENT_ACTOR_REQUIREMENT.json"]);actor.latest_known_lower_bound=A.cost.new_known_lower_bound_seconds;
 actor.failed228_actual_wrapper_cost=A.cost.actual_whole_wrapper_seconds;actor.actual_failed_receipt=A.receipt;
 f["ROOT_CURRENT_ACTOR_REQUIREMENT.json"]=j(actor);
 const a=JSON.parse(pending["ACTIVATION.TEMPLATE.json"]);
 a.status="DISABLED_SOLE228R1_CURRENT_REVIEW_ROOT797_REQUIRED_ACTUAL228_COST_BOUND";
 a.prior_accounting.historical_evidence.push(event);a.latest_root_accounting_observation=observation;
 a.original228_failed_run=event;
 a.required_original228_receipt_before_activation={raw_complete_receipt:A.receipt,receipt_kind:"ROOT_AUTHENTICATED_FULL_REDACTED_PUBLIC_RECEIPT",actual_full_wrapper_seconds:A.cost.actual_whole_wrapper_seconds,actual_raw_compile_log:A.log,known_new_lower_bound_seconds:A.cost.new_known_lower_bound_seconds,Root_binding_required:true,Root_intake:A.intake,actual_receipt_available:true,leaf_seconds_not_added:A.cost.failed_leaf_seconds_included_not_added};
 a.activation_instructions="Disabled sole228r1 proof-repair retry only. Complete original failed228 public receipt and exact2621-byte raw log are bound through Root's22-check actual intake; its63.810028137 whole-wrapper charge is counted once in5617.1150358809926, with the36.694869217 leaf included rather than added. Preserve the original hook2620-byte stripped-excerpt qualification and separate DATA transport2.005219636. Root must provide a fresh actual797 task/fence/expiry, unique activation, genuine current-control review, current operative lower-bound ledger including any later events and deduplication. No consumed original228 fence1/grant reuse. Same35 providers/51 identities/62 parts, full17 and2+2 outputs; no provider or accepted-stage repeats and no original26 consumer. Exact totalnull and70705 UNKNOWN remain.";
 f["ACTIVATION.TEMPLATE.json"]=j(a);
 const req=JSON.parse(pending["ACTIVATION_REQUIREMENTS.json"]);
 req.required_before_activation[1]="Bind the already-recovered complete original52519490958 public receipt and actual63.810028137 whole-wrapper charge once; preserve the pending observation as historical.";
 req.required_before_activation[2]="Fresh operative lower-bound ledger includes actual failed228 once and every later actual event; observed5617.1150358809926, exact total null plus70705 UNQUANTIFIED retained.";
 req.actual_failed_wrapper_receipt=A.receipt;req.actual_failed_wrapper_seconds=A.cost.actual_whole_wrapper_seconds;req.actual_failed_intake=A.intake;
 req.actual_raw_log=A.log;req.actual_known_lower_bound_seconds=A.cost.new_known_lower_bound_seconds;req.operative_ledger=null;
 f["ACTIVATION_REQUIREMENTS.json"]=j(req);
 const input=JSON.parse(pending["INPUT_BINDINGS.json"]);
 input.status="DISABLED_CURRENT_CONTROL_REVIEW_AND_FRESH_ROOT797_AUTHORITY_REQUIRED_ACTUAL228_FAILURE_BOUND";
 input.pins.activation_template=fp(f["ACTIVATION.TEMPLATE.json"]);input.pins.current_actor_requirement=fp(f["ROOT_CURRENT_ACTOR_REQUIREMENT.json"]);
 input.pins.original228_actual_intake=A.intake;input.pins.original228_public_receipt=A.receipt;input.pins.original228_raw_compile_log=A.log;
 input.pin_paths.original228_actual_intake="failure228/ROOT_FAILED_NATIVE_INTAKE.json";input.pin_paths.original228_public_receipt="failure228/LEAN_VERIFICATION.redacted.json";input.pin_paths.original228_raw_compile_log="failure228/compile.log";
 input.accounting=observation;delete input.authority.original228_full_receipt;delete input.authority.original228_whole_wrapper_seconds;
 input.original228_failure=event;input.actual228_failure_binding=A;
 input.qualification="Author DATA-only disabled228r1 proposal. Same repaired17/full17,35 providers/51 identities/62 parts and unchanged stage engine. Root's actual original228 failure, complete public receipt and exact raw log are whole-bound. Its63.810028137 charge is counted once in5617.1150358809926; the leaf is not added separately. Earlier pending-cost metadata is retained as history. No native/helper/controller/probe/ref/provider action, original26 consumer, source-proof or old-suite rerun. Root alone supplies fresh authority/current review/operative accounting.";
 f["INPUT_BINDINGS.json"]=j(input);
 const originalDelta=JSON.parse(pending["EXACT_CONTROLLER_DELTA.json"]),D=clone(originalDelta);
 for(const d of D.metadata){
  const before=f[d.baseline_path],after=f[d.current_path],x=exactJsonDelta(before,after,H);
  for(const k of ["before","after","operations","key_orders"])d[k]=x[k];
 }
 D.late_actual_failure_binding=A;D.original_pending_metadata_retained=true;D.runner_workflow_changed_for_late_binding=false;
 f["EXACT_CONTROLLER_DELTA.json"]=j(D);
 const latePaths=changed.filter(path=>f[path]!==undefined&&typeof f[path]==="string"&&path.endsWith(".json"));
 const lateMetadata=latePaths.map(path=>({baseline_path:"reference/pending228r1/"+path,current_path:path,...exactJsonDelta(pending[path],f[path],H)}));
 f["LATE_ACTUAL228_LEDGER_DELTA.json"]=j({schema:"p196-228r1-exact-late-actual-failure-binding-v1",authority:A,metadata:lateMetadata,runner_unchanged:true,workflow_unchanged:true,source_audit_unchanged:true,provider_runtime_helper_bytes_unchanged:true,old_pending_metadata_preserved:true,raw_native_receipt_parsed_or_reserialized:false,source_control_suites_rerun:0,native:0});
 f["PENDING_PREIMAGE_BODY_MAP.json"]=j({schema:"p196-228r1-complete-pending-cost-preimage-custody-v1",body_count:Object.keys(pending).length,files:map,qualification:"Complete111-body author309/14 preparation is retained before Root's late actual failure receipt. Only current receipt/accounting metadata is advanced; original runner/workflow/source/provider bytes remain exact. The earlier pending receipt/cost wording is historical, not a current claim."});
 return {files:f,late_metadata:lateMetadata,pending_map:map,actual_event:event,observation};
}