function buildD5OriginalPrefixControls(U,input){
 const clone=x=>JSON.parse(JSON.stringify(x));const eq=(a,b)=>JSON.stringify(U.canon(a))===JSON.stringify(U.canon(b));const checks=[];
 function ck(label,pass){checks.push({label,pass:!!pass});}
 function exactReplace(text,before,after,label){const n=text.split(before).length-1;if(n!==1)throw Error(label+": expected one literal, got "+n);return text.replace(before,after);}
 const oldPlan=JSON.parse(input.plan_text),plan=clone(oldPlan),selected=input.inventory.rows.filter(x=>x.selected_for_current_prefix);
 const group="d5tail34prefix5",concurrency="e8-root190-d5-tail34-prefix5-exclusive";
 plan.groups={[group]:selected.map(x=>clone(x.original_target))};
 const b=oldPlan.activation_preflight,t=input.inventory.scheduling;
 const stageEstimate=selected.length*t.max_total_seconds;
 plan.activation_preflight={
  status:"ORIGINAL_SOURCE_AND_CACHE_AUTHORITIES_CLOSED_CURRENT_CONTROL_REVIEW_PENDING",
  baseline_controls:{plan:U.textPin(input.plan_text),workflow:U.textPin(input.workflow_text),bootstrap:U.textPin(input.bootstrap_text)},
  baseline_activated_cached_D6:{activation:"8ab98560998d5fbde39d17597f539c89915166e4",run_id:52593336571,job_id:162740225793,root_reported_status:"Control fetch and exact accepted restoration SUCCESS; native step IN_PROGRESS. This report is supplied by Root, not independently refetched in this preparation.",current_inputs_unchanged:true},
  original_terminal_run:{run_id:52552874764,activation:"64712ef55a1a37ba9eccfba9e67ca4a79dc6ed75",audit_index:input.inventory.original_audit_index,logical_report:input.inventory.original_logical_report,logical_whole_GET_FORBIDDEN:true,stopping_cause:input.inventory.stopping_cause,compact_original34_handoff:input.inventory.coordination_handoff},
  source_inventory:input.inventory_pin,
  original_sources_unchanged:true,
  source_generation:0,
  prior_source_authorities:input.inventory.prior_source_authorities,
  accepted15_provider_authority:input.inventory.accepted15_authority,
  accepted15_not_selected:true,
  original_failed1024_not_selected:[51264,54336],
  selected_original_scope:{group:"d5bulk03",native_sequences:[6,7,8,9,10],starts:selected.map(x=>x.range.start),count_each:1024,intervals:[[56384,61504]],target_count:5,potential_new_indices:5120},
  remaining_original29:{status:"DEFERRED_UNSELECTED_NO_NATIVE_FAILURE_OR_ACCEPTANCE_CLAIM",inventory:input.inventory_pin,ordinals:input.inventory.deferred_ordinals,target_count:29,potential_indices:29696},
  restoration_classification:"UNCHANGED_REVIEWED_D6_514_PROVIDER_SUPERSET_USED_FOR_D5_NOT_A_MINIMAL_D5_RESTORE",
  exact_D5_containment:{source_roots:input.inventory.restoration.d5_import_containment.direct_roots,required_modules:332,required_files:664,required_edges:609,missing:[],original332_restore:input.inventory.restoration.old332_authority,complete_checked_inventory:input.inventory_pin,all_original_identity_fields_equal:true,provider_body_acquisitions:0},
  current514_restore:b.current514_restore,
  import_projection_peer:b.import_projection_peer,
  cache_controller_source_peer:b.cache_controller_source_peer,
  cache_production_author:b.cache_production_author,
  cache_production_peer:b.cache_production_peer,
  cache_ready_handoff:b.cache_ready_handoff,
  cache_preservation_commit:b.cache_preservation_commit,
  exact_cache_index:b.exact_cache_index,
  cache_counts:b.cache_counts,
  request_count_scope:b.request_count_scope,
  raw_part_objects:b.raw_part_objects,
  packed_transport_objects:b.packed_transport_objects,
  covered_missing_or_corrupt_policy:b.covered_missing_or_corrupt_policy,
  uncovered_policy:b.uncovered_policy,
  source_checkpoint_is_historical_provenance:true,
  actual_source_binding:"Controller02 fetches each unchanged original source_pin. Bootstrap verifies all three exact controls and records actual GITHUB_SHA. Root preserves these five required source entries and the exact controls in its activation commit.",
  required_activation_source_entries:selected.map(x=>({path:x.relative,mode:"100644",type:"blob",sha:x.source_pin.git_blob})),
  independent_concurrency_group:concurrency,
  infrastructure_minutes:clone(b.infrastructure_minutes),
  per_proof_limits_unchanged:true,
  scheduling:{method:"Bounded five-target prefix from observed original1024 all-three-stage costs, with explicit quota/publication planning reserves. This is not a runtime guarantee.",authority:t.authority,observed_1024_count:t.observed_1024_count,observed_max_three_stage_seconds:t.max_total_seconds,observed_mean_three_stage_seconds:t.mean_total_seconds,all34_at_observed_mean_seconds:t.all34_at_mean_seconds,all34_at_observed_max_seconds:t.all34_at_max_seconds,native_step_seconds:5400,selected_targets:5,selected_at_observed_max_seconds:stageEstimate,planning_primary_wait_reserve_seconds:3600,planning_publication_and_cleanup_reserve_seconds:600,total_planning_seconds:stageEstimate+4200,planning_margin_seconds:5400-(stageEstimate+4200),completion_guaranteed:false,whole34_not_selected:true,timeout_extension:0,multiple_API_waits_or_harder_original_proofs_can_still_interrupt:true},
  unchanged_controller_continuation_behavior:input.behavior_pin,
  first_cached_run_restore_status_required_before_activation:true,
  Root_activation_preconditions:"Root verifies the successful first cached restoration status, current exact source/admission exclusions, final current control review, source entries, and branch lease before activation. Existing D6 and fixed3 jobs are unchanged.",
  source_modules:5,principal_endpoints:5,finite_index_credit:0,actual_native_invocations:0,accepted_old_compile:0,accepted_old_replay:0,original_artifact_requests:0,
  currently_active_fixed3_controls_not_modified:b.currently_active_fixed3_controls_not_modified,
  execution_owner:"Root",control_review_pending:true,activation_authorized_here:false,full_D5_or_HeadRigid7_not_claimed:true,P196:"UNRESOLVED"
 };
 const plan_text=JSON.stringify(plan)+"\n",plan_pin=U.textPin(plan_text);
 const m=/^CONTROL_PINS_JSON=r'''([^\n]+)'''$/m.exec(input.bootstrap_text);if(!m)throw Error("Missing exact CONTROL_PINS_JSON");
 const oldCP=JSON.parse(m[1]),newCP=clone(oldCP);newCP["plan.json"]={git_blob_sha:plan_pin.git_blob,bytes:plan_pin.bytes,sha256:plan_pin.sha256};
 const newControlLine="CONTROL_PINS_JSON=r'''"+JSON.stringify(newCP)+"'''";
 const bootstrap_text=exactReplace(input.bootstrap_text,m[0],newControlLine,"bootstrap plan descriptor");
 const workflow_edits=[
  {label:"independent concurrency",before:"  group: "+b.independent_concurrency_group+"\n",after:"  group: "+concurrency+"\n"},
  {label:"one selected group",before:"        cohort: [d6first1088]\n",after:"        cohort: ["+group+"]\n"},
  {label:"plan environment SHA",before:"      P196_PLAN_SHA256: '"+U.textPin(input.plan_text).sha256+"'\n",after:"      P196_PLAN_SHA256: '"+plan_pin.sha256+"'\n"},
  {label:"embedded plan descriptor",before:m[0],after:newControlLine}
 ];
 let workflow_text=input.workflow_text;for(const e of workflow_edits)workflow_text=exactReplace(workflow_text,e.before,e.after,e.label);
 let inverseW=workflow_text;for(const e of [...workflow_edits].reverse())inverseW=exactReplace(inverseW,e.after,e.before,"inverse "+e.label);
 const inverseB=exactReplace(bootstrap_text,newControlLine,m[0],"inverse bootstrap");
 const inversePlan=clone(plan);inversePlan.groups=clone(oldPlan.groups);inversePlan.activation_preflight=clone(oldPlan.activation_preflight);
 ck("old plan compact bytes are exact",JSON.stringify(oldPlan)+"\n"===input.plan_text);
 ck("whole plan two-field inverse exact",JSON.stringify(inversePlan)+"\n"===input.plan_text);
 ck("whole workflow four-group inverse exact",inverseW===input.workflow_text);
 ck("whole bootstrap one-group inverse exact",inverseB===input.bootstrap_text);
 for(const k of Object.keys(oldPlan))if(!["groups","activation_preflight"].includes(k))ck("unchanged executable plan field "+k,eq(oldPlan[k],plan[k]));
 ck("selected five original plan rows exact",eq(plan.groups[group],input.inventory.rows.slice(0,5).map(x=>x.original_target)));
 ck("only one group of five",Object.keys(plan.groups).length===1&&plan.groups[group].length===5);
 ck("all five prospective modules absent from accepted514",selected.every(x=>!input.restore.files.some(f=>f.module===x.module)));
 ck("all five imports present in accepted514",selected.every(x=>x.imports.every(m=>input.restore.files.filter(f=>f.module===m).length===2)));
 ck("all five sources retain exact bytes",selected.every(x=>eq(U.textPin(x.source_body),x.source_pin)));
 ck("all selected original classification is NOT_REACHED",selected.every(x=>x.original_classification.status==="NOT_REACHED_BY_NATIVE_DRIVER_IN_COMPLETE_TERMINAL_CENSUS"));
 ck("public hI/sourceCheck5 statements retained",selected.every(x=>x.source_body.includes(`theorem valid (hI : D2Inverse) : ValidRange (sourceCheck5 hI) ${x.range.start} 1024 :=`)));
 ck("five endpoints remain original",selected.every(x=>x.endpoints.length===1&&x.endpoints[0]===x.module.slice(5)+".valid"));
 ck("all29 deferred are not in current group",input.inventory.rows.slice(5).every(x=>!plan.groups[group].some(y=>y.module===x.module)));
 ck("accepted15 and failed2 are unselected",input.inventory.accepted15_excluded.every(a=>!selected.some(x=>x.module===a.module))&&selected.every(x=>![51264,54336].includes(x.range.start)));
 ck("whole34 would exceed native90 at observed mean",t.all34_at_mean_seconds>5400);
 ck("five observed-max estimate plus reserves fits unchanged5400",stageEstimate+4200<5400);
 ck("no runtime guarantee asserted",plan.activation_preflight.scheduling.completion_guaranteed===false);
 ck("existing job245 and per-proof caps unchanged",plan.limits.job_minutes===245&&plan.limits.cpu_seconds===1200&&plan.limits.wall_seconds===1260&&plan.limits.proof_cpus===1&&plan.limits.address_space_bytes===8589934592);
 ck("unchanged514 exact restore pin",eq(plan.restore_plan,oldPlan.restore_plan)&&plan.restored_modules===514&&plan.restored_files===1028&&plan.restored_bytes===512082051);
 ck("unchanged cache33 index pin",eq(plan.restore_cache,oldPlan.restore_cache)&&plan.activation_preflight.cache_counts.bundles===33);
 ck("raw4 and packed96 retained",plan.activation_preflight.raw_part_objects===4&&plan.activation_preflight.packed_transport_objects===96);
 ck("controller02 and Gate02 exact",eq(plan.controller,oldPlan.controller)&&eq(plan.gate,oldPlan.gate));
 ck("bootstrap only plan descriptor changed",eq(newCP["controller.py"],oldCP["controller.py"])&&eq(newCP["gate.py"],oldCP["gate.py"]));
 ck("workflow embeds exact standalone bootstrap",workflow_text.includes(bootstrap_text.trimEnd().split("\n").map(x=>"          "+x).join("\n")));
 ck("workflow native90 remains",workflow_text.includes("id: gate\n        timeout-minutes: 90"));
 ck("workflow restore75 remains",workflow_text.includes("id: prepare\n        timeout-minutes: 75"));
 ck("workflow bootstrap65 remains",workflow_text.includes("id: controls\n        timeout-minutes: 65"));
 ck("workflow noncancelling single job remains",workflow_text.includes("cancel-in-progress: false")&&workflow_text.includes("max-parallel: 1")&&workflow_text.includes("timeout-minutes: 245"));
 ck("terminal evidence and quota backup retained",workflow_text.includes("${{ env.P196_ROOT }}/API_QUOTA_WAIT.jsonl")&&workflow_text.includes("${{ env.P196_ROOT }}/diagnostic_objects/**")&&workflow_text.includes("${{ env.P196_ROOT }}/input_sources/**"));
 ck("fixed3 protected descriptors unchanged",eq(plan.activation_preflight.currently_active_fixed3_controls_not_modified,b.currently_active_fixed3_controls_not_modified));
 ck("current activated D6 controls not rewritten",input.active_D6_pins.plan.git_blob===U.textPin(input.plan_text).git_blob&&input.active_D6_pins.workflow.git_blob===U.textPin(input.workflow_text).git_blob&&input.active_D6_pins.bootstrap.git_blob===U.textPin(input.bootstrap_text).git_blob);
 ck("Root activation only",plan.activation_preflight.activation_authorized_here===false&&plan.activation_preflight.execution_owner==="Root");
 const response_upper=4*Math.ceil(plan_pin.bytes/3)+12288;
 ck("plan raw JSON response below unchanged1MiB cap",response_upper<1048576);
 return {schema:"p196.frontier190.original-d5-prefix5-controls.v1",group,concurrency,plan,plan_text,plan_pin,workflow_text,workflow_pin:U.textPin(workflow_text),bootstrap_text,bootstrap_pin:U.textPin(bootstrap_text),whole_inverse:{plan:{fields:["groups","activation_preflight"],before:{groups:oldPlan.groups,activation_preflight:oldPlan.activation_preflight},after:{groups:plan.groups,activation_preflight:plan.activation_preflight},exact:JSON.stringify(inversePlan)+"\n"===input.plan_text},workflow:{edits:workflow_edits,exact:inverseW===input.workflow_text},bootstrap:{before:m[0],after:newControlLine,exact:inverseB===input.bootstrap_text}},checks,response_upper,activation_source_entries:plan.activation_preflight.required_activation_source_entries,old_native_repeated:0,new_native_invocations:0,source_generation:0,original_requests:0,ref_mutations:0};
}
