function verifyLateActual228Binding(files,H,applyJsonDelta){
 const checks=[],cache=new Map(),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p=x=>JSON.parse(files[x]);
 const fp=s=>{if(!cache.has(s))cache.set(s,H.fingerprint(s));return cache.get(s);};
 const add=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const pin=(s,x)=>{const q=fp(s);return q.bytes===x.bytes&&q.sha256===x.sha256&&q.git_blob_sha1===x.git_blob_sha1;};
 const M=p("PENDING_PREIMAGE_BODY_MAP.json"),A=p("LATE_ACTUAL228_BINDING.json"),L=p("LATE_ACTUAL228_LEDGER_DELTA.json"),D=p("EXACT_CONTROLLER_DELTA.json");
 const old=path=>files[M.files[path].retained_path],oldp=path=>JSON.parse(old(path));
 const bad=Object.entries(M.files).filter(([_,x])=>typeof files[x.retained_path]!=="string"||!pin(files[x.retained_path],x)).map(([path])=>path);
 add("all111_pending_preimages_whole",M.body_count===111&&Object.keys(M.files).length===111&&bad.length===0,{mismatches:bad});
 const previousReport=oldp("AUTHOR_CURRENT_DELTA_REPORT.json");
 add("previous309_retained_no_rerun",previousReport.comparisons===309&&previousReport.failures.length===0);
 add("eight_late_metadata_groups",L.metadata.length===8);
 for(const x of L.metadata){
  add("late_preimage:"+x.current_path,pin(files[x.baseline_path],x.before));
  add("late_current:"+x.current_path,pin(files[x.current_path],x.after));
  add("late_forward:"+x.current_path,applyJsonDelta(files[x.baseline_path],x,false)===files[x.current_path]);
  add("late_inverse:"+x.current_path,applyJsonDelta(files[x.current_path],x,true)===files[x.baseline_path]);
 }
 for(const path of ["HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt","source/OneEightLow111SmallSurvivorSuccessor.lean.txt","source/OneEightLow111SmallSurvivorSuccessorAudit.lean.txt","ACCEPTED_OBJECT_IDENTITIES_51.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","SOURCE_IMPORT_CLOSURE.json","STANDARD_LIBRARY_PINS.json","QUERY_INVENTORY.json","COUNT_JOIN_EVIDENCE.json","PUBLIC_EVIDENCE_EXPORT.py","reference/SHARED_LEAF_FAILURE_EXCERPT.py","COMPOSITE_SOURCE_AUTHORITY.json"])add("unchanged_after309:"+path,files[path]===old(path));
 add("same_five_runner_eight_workflow_groups",eq(D.runner_operations,oldp("EXACT_CONTROLLER_DELTA.json").runner_operations)&&eq(D.workflow_operations,oldp("EXACT_CONTROLLER_DELTA.json").workflow_operations)&&D.runner_operations.length===5&&D.workflow_operations.length===8);
 for(const x of D.metadata){
  add("final_original_forward:"+x.current_path,applyJsonDelta(files[x.baseline_path],x,false)===files[x.current_path]);
  add("final_original_inverse:"+x.current_path,applyJsonDelta(files[x.current_path],x,true)===files[x.baseline_path]);
 }
 const original=p("BASELINE_ORIGINAL_BODY_MAP.json");
 add("all72_original_bodies_exact",Object.keys(original.files).length===72&&Object.values(original.files).every(x=>pin(files[x.retained_path],x)));
 for(const [path,x] of [["failure228/ROOT_FAILED_NATIVE_INTAKE.json",A.intake],["failure228/LEAN_VERIFICATION.redacted.json",A.receipt],["failure228/compile.log",A.log]])add("whole_actual:"+path,pin(files[path],x));
 const intake=p("failure228/ROOT_FAILED_NATIVE_INTAKE.json"),cost=A.cost;
 add("Root_intake_exact_cost_receipt_log",eq(intake.cost,cost)&&eq(intake.public_receipt,A.receipt)&&eq(intake.exact_original_compile_log,A.log));
 add("Root22_history_retained",intake.checks.length===22&&intake.initial_checks.length===22&&intake.observer_corrections.length===3&&A.Root_comparisons===22);
 add("same_actual_run",intake.native.run_id===52519490958&&intake.native.job_id===162485009231&&intake.native.head==="cc543957bb4e435f6f2d833db035925b4c7f0d34"&&intake.native.artifact_id===18142699234);
 add("actual_failed_not_admitted",intake.component_admission===false&&intake.canonical_pool_admission===false&&intake.replay==="UNRUN"&&intake.full_literal_audit==="UNRUN");
 add("whole_charge_includes_leaf",cost.actual_whole_wrapper_seconds==="63.810028137"&&cost.failed_leaf_seconds_included_not_added==="36.694869217"&&cost.already_counted_once===true);
 function dec(s){const [a,b=""]=s.split(".");if(b.length>13)throw Error("Unexpected scale");return BigInt(a)*10000000000000n+BigInt(b.padEnd(13,"0"));}
 add("exact_lower_bound_arithmetic",cost.prior_known_lower_bound_seconds==="5553.3050077439926"&&cost.new_known_lower_bound_seconds==="5617.1150358809926"&&dec(cost.prior_known_lower_bound_seconds)+dec(cost.actual_whole_wrapper_seconds)===dec(cost.new_known_lower_bound_seconds));
 add("separate_DATA_transport",cost.DATA_transport_seconds_separate==="2.005219636"&&cost.optional_transport_not_zero_claimed===true);
 add("exact_total_remains_unknown",cost.exact_total_seconds===null&&cost.old70705==="INTERRUPTED_UNKNOWN"&&cost.unknown_remainder==="UNQUANTIFIED");
 add("receipt_opaque_not_reserialized",A.raw_receipt_JS_parsed===false&&A.raw_receipt_reserialized===false&&L.raw_native_receipt_parsed_or_reserialized===false);
 add("raw2621_exact_not_reconstructed",A.log.bytes===2621&&A.log.git_blob_sha1==="2622b4282d4268621cca8f52cf0b59e854f0bd2d"&&A.log.sha256==="02124e6706c826e1aef15052f899f69e9a40a313fee92d93b01d61ef9518122c");
 const before=oldp("failure228/FAILED_RUN_OBSERVATION.json"),failure=p("failure228/FAILED_RUN_OBSERVATION.json");
 add("pending_preimage_preserved",before.original_raw_log===null&&before.complete_native_receipt===null&&before.actual_whole_wrapper_seconds===null&&before.cost_unknown_not_zero===true);
 add("current_receipt_and_log_bound",eq(failure.original_raw_log,A.log)&&eq(failure.complete_native_receipt,A.receipt)&&failure.complete_receipt_kind==="ROOT_AUTHENTICATED_FULL_REDACTED_PUBLIC_RECEIPT"&&failure.actual_whole_wrapper_seconds===cost.actual_whole_wrapper_seconds);
 add("stripped_excerpt_qualification_retained",failure.hook_original_bytes_read===2621&&failure.hook_rendered_excerpt_bytes===2620&&failure.leaf_seconds_added_to_ledger===false&&failure.original_hook_excerpt_qualification_retained===true);
 const i=p("INPUT_BINDINGS.json"),a=p("ACTIVATION.TEMPLATE.json"),o=p("CURRENT_ACCOUNTING_OBSERVATION.json"),h=p("PRESERVED_HISTORY.json"),oh=oldp("PRESERVED_HISTORY.json"),oa=oldp("ACTIVATION.TEMPLATE.json");
 add("current_observation_consistent",eq(i.accounting,o)&&eq(a.latest_root_accounting_observation,o)&&eq(h.latest_observation,o)&&o.known_lower_bound_seconds===cost.new_known_lower_bound_seconds);
 add("earlier_observation_whole",eq(o.retained_earlier_observation,oldp("CURRENT_ACCOUNTING_OBSERVATION.json")));
 add("prior_history_exact_prefix",h.events.length===oh.events.length+1&&eq(h.events.slice(0,-1),oh.events));
 add("prior_activation_history_exact_prefix",a.prior_accounting.historical_evidence.length===oa.prior_accounting.historical_evidence.length+1&&eq(a.prior_accounting.historical_evidence.slice(0,-1),oa.prior_accounting.historical_evidence));
 const kind="original228_actual_failed_compile_full_receipt_and_unique_charge";
 add("actual_cost_event_once_each",h.events.filter(x=>x.kind===kind).length===1&&a.prior_accounting.historical_evidence.filter(x=>x.kind===kind).length===1);
 add("actual_event_consistent",eq(h.events.at(-1),a.prior_accounting.historical_evidence.at(-1))&&eq(i.original228_failure,h.events.at(-1))&&eq(a.original228_failed_run,h.events.at(-1)));
 add("already_counted_no_repeat",h.events.at(-1).already_included_in_known_lower_bound===true&&h.events.at(-1).charge_must_not_be_added_again===true);
 add("operative_ledger_still_null",a.prior_accounting.prior_consumed_seconds===null&&a.prior_accounting.all_column50_seconds===null&&a.prior_accounting.all_column50_known_lower_bound_seconds===null&&o.fresh_activation_ledger===null&&i.authority.operative_ledger===null);
 add("fresh_authority_unset",Object.values(i.authority).every(x=>x===null)&&a.enabled===false&&a.activation_id===null&&a.approved_preparation_commit===null&&a.current_control_review_pin===null&&a.approved_task_id===null&&a.task===null);
 add("fresh797_not_oldf1",eq(i.required_actual_actor,{owner:"bowen",agentNumber:797,task:null,fence:null,expiresAt:null})&&eq(a.required_actual_actor,i.required_actual_actor)&&p("ROOT_CURRENT_ACTOR_REQUIREMENT.json").fence===null);
 add("actor_current_cost_observation",p("ROOT_CURRENT_ACTOR_REQUIREMENT.json").latest_known_lower_bound===cost.new_known_lower_bound_seconds&&p("ROOT_CURRENT_ACTOR_REQUIREMENT.json").failed228_actual_wrapper_cost===cost.actual_whole_wrapper_seconds);
 add("actual_receipt_ready_Root_final_binding_required",a.required_original228_receipt_before_activation.actual_receipt_available===true&&a.required_original228_receipt_before_activation.Root_binding_required===true&&eq(a.required_original228_receipt_before_activation.raw_complete_receipt,A.receipt));
 for(const key of ["source_scope","provider_selection","count_joins","resources","runtime","shared_failure_hook","approved_public_evidence_helper"])add("current_scope_unchanged:"+key,eq(i[key],oldp("INPUT_BINDINGS.json")[key]));
 add("no_execution_or_enabled_files",Object.values(i.execution).every(x=>x===0)&&!Object.prototype.hasOwnProperty.call(files,"ACTIVATION.json")&&!Object.prototype.hasOwnProperty.call(files,"CURRENT_CONTROL_REVIEW.json"));
 for(const [name,x] of Object.entries(i.pins))add("current_full_pin:"+name,typeof files[i.pin_paths[name]]==="string"&&pin(files[i.pin_paths[name]],x));
 return {schema:"p196-228r1-author-late-actual-binding-checks-v1",status:checks.every(x=>x.pass)?"PASS_AUTHOR_DATA_ONLY_GENUINE_CURRENT_REVIEW_PENDING":"FAIL",comparisons:checks.length,failures:checks.filter(x=>!x.pass),checks,
 initial_author309:{comparisons:309,rerun:false,report:fp(old("AUTHOR_CURRENT_DELTA_REPORT.json"))},
 old_source_and_control_suites:0,Root22_actual_suite_rerun:0,native:0,controller:0,helper:0,provider:0,ref:0,
 qualification:"Only late actual-failure receipt/accounting custody and exact inverse are newly checked. Initial309 author observations are retained and their unchanged runner/workflow/source/provider scope is bound. Root22 is reused as authority, not rerun. No independent control approval or native admission is claimed."};
}