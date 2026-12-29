
const copy=v=>JSON.parse(JSON.stringify(v)), json=v=>JSON.stringify(v,null,2)+"\n", pin=H.fingerprint;
const put=(p,t)=>{ if(typeof t!=="string") throw new Error("Nontext "+p); files[p]=t; return pin(t); };
const oldM=JSON.parse(F["KNOWN_ACCEPTED_PROVIDER_RECORDS.json"]),oldI=JSON.parse(F["KNOWN_HISTORICAL_IDENTITIES_54.json"]),oldG=JSON.parse(F["SOURCE_IMPORT_CLOSURE.json"]),oldT=JSON.parse(F["TARGET_SPECIFICATION.json"]),baseI=JSON.parse(F["baseline/INPUT_BINDINGS.json"]),oldTemplate=JSON.parse(F["ACTIVATION.TEMPLATE.PENDING.json"]),oldD=JSON.parse(F["STATIC_CONTROLLER_DELTA.json"]);
const files={},A=accepted.admission.data,O=accepted.transport.data,origin=(v)=>({commit:P.supplier_publication,path:v.origin.path,...v.pin});
if(A.module!==O.module || A.exact_source!==accepted.source.pin.git_blob_sha1 || A.exact_audit!==pin(F["supplier236/FULL_AUDIT_UNADMITTED.lean.txt"]).git_blob_sha1) throw new Error("Actual supplier identity mismatch");
if(A.component_status!=="ADMITTED" && !String(A.component_status).includes("ADMIT") && !String(A.component_status).includes("THREE_PASS")) throw new Error("Unexpected admission status "+A.component_status);
const expected={module:O.module,...copy(O.original_object)};
const admitted={
 module:O.module,encoding:O.encoding,
 parts:O.parts.map(part=>({...copy(part),commit:P.supplier_publication})),
 expected_object:expected,
 provenance:{kind:"ROOT_ADMITTED_ORIGINAL_GENERATED_PROVIDER",scope:"236repair03",native_run:A.native.run_id,original_native_head:A.native.head,source:"Whole actual Root admission, opaque public receipt and original encoded-object transport; no provider execution, reconstruction or physical-cache claim by this preparation."},
 admission:{root_admission:origin(accepted.admission),actual_receipt:origin(accepted.receipt),transport:origin(accepted.transport)}
};
const identity={path:"objects/"+O.module+".olean",resolved_path:null,exists:null,...copy(O.original_object),symlink:false,unchanged_during_read:null,
 expected:{bytes:O.original_object.bytes,sha256:O.original_object.sha256,git_blob_sha1:O.original_object.git_blob_sha1},
 binding_match:true,module:O.module,baseline_path:null,status:"ROOT_ADMITTED_ORIGINAL_GENERATED_PROVIDER",identity_scope:"Exact Root-admitted original output; no current physical-cache claim.",
 root_admission:origin(accepted.admission),actual_receipt:{...origin(accepted.receipt),raw_preserved:true}};
const I=copy(oldI);
I.schema="p196-closed-historical-identities237-v1"; I.complete=true; I.status="55_EXACT_HISTORICAL_IDENTITIES_WITH_ACTUAL234REPAIR01_235_236REPAIR03";
I.objects.push(identity); I.unresolved=[]; I.original54={...pin(F["KNOWN_HISTORICAL_IDENTITIES_54.json"]),status:"Historical pending237 snapshot preserved unchanged"};I.original54_records_unchanged=true;
I.qualification="Historical identity registry only.55 original object identities,39 selected reachable providers; all prior54 rows exact. Accepted236repair03 replaces the pending supplier slot only, never any failed236 object. No fresh physical-cache claim.";
const identityPin=put("ACCEPTED_OBJECT_IDENTITIES_55.json",json(I));
const M=copy(oldM);
M.schema="p196-closed-accepted-object-carriers-v1";M.complete=true;M.status="39_ACTUALLY_ADMITTED_REQUIRED_PROVIDERS_CLOSED_DISABLED";
M.known_accepted_provider_count=39;M.known_encoded_parts=92;M.known_decoded_object_bytes=88785968;M.objects.push(admitted);M.unresolved=[];M.physical_custody_sha256=identityPin.sha256;M.final_manifest_emitted=true;
M.provenance={pending38_manifest:pin(F["KNOWN_ACCEPTED_PROVIDER_RECORDS.json"]),prior38_rows_unchanged:true,original36:pin(F["baseline/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),original36_rows_unchanged:true,actual236repair03:admitted.admission};
M.qualification="Complete original object carriers for the exact sole237 import closure.39 providers,92 encoded parts,88785968 decoded bytes. No provider compilation, replay, decoding or restoration by this preparation. Root alone may activate the reviewed native workflow.";
const manifestPin=put("CLOSED_ACCEPTED_OBJECT_MANIFEST.json",json(M));
const target=copy(oldT);
target.source_review_scope="Genuine Root108 comparisons/22 assessments preserved without rerun; original17 and full literal17 with26 expanded definitions remain byte-exact. All three direct suppliers are now actually admitted:234repair01,235 and236repair03. Source237 itself remains uncompiled and unadmitted.";
target.actual_direct_supplier_publications={
 OneEightLow111ThirteenSevenContraction:P.supplier_publication,
 OneEightLow111ThirteenEightSuccessor:"8920140e390b1a64a48b2ff3515f3ad3ae236f5c",
 OneEightLow111FiveThirteenNineSuccessor:"ab4857452f44346e5d14ffe0d33ae09fac31e9ac"};
put("TARGET_SPECIFICATION.json",json(target));
const G=copy(oldG);
G.schema="p196-source237-closed-accepted-import-graph-v1";G.status="ACTUAL39_PROVIDER_CLOSURE_COMPLETE_FRESH_CONTROL_AUTHORITY_REQUIRED";
G.known_accepted_provider_count=39;G.unresolved=[];G.historical_identity_count_available=55;G.known_encoded_parts=92;G.final_encoded_parts=92;G.known_decoded_object_bytes=88785968;G.final_decoded_object_bytes=88785968;G.execution_ready=false;G.all_fresh_authority=null;
G.current_accepted_supplier=admitted.admission;G.pending_graph=pin(F["SOURCE_IMPORT_CLOSURE.json"]);G.physical_custody=identityPin;G.closed_manifest=manifestPin;
G.qualification="Direct imports are exactly236,235,234. The39-provider graph preserves all prior38 edges and adds no project imports; actual236repair03 has the already-recorded sole228 import. Closed dependency custody does not authorize execution.";
put("SOURCE_IMPORT_CLOSURE.json",json(G));
const changes=[];
const replace=(s,label,before,after,occurrences=1)=>{const n=s.split(before).length-1;if(n!==occurrences) throw new Error(label+" count "+n);changes.push({label,before,after,occurrences});return s.split(before).join(after);};
let runner=F["draft/HOSTED_RUNNER.py.txt"];
runner=replace(runner,"actual55_physical_identity_binding",
 'PHYSICAL_CUSTODY = (53860, "c2ed72a5a5f35ed0f20cea72efc669e1c43b01fbfb3e459f51757f9043d67a95")\nPHYSICAL_CUSTODY_GIT = "22d8cad491b35ace1f6bb29c0957dc94b5fc93aa"',
 'PHYSICAL_CUSTODY = ('+identityPin.bytes+', "'+identityPin.sha256+'")\nPHYSICAL_CUSTODY_GIT = "'+identityPin.git_blob_sha1+'"');
runner=replace(runner,"current_source_peer_and_actual_supplier_scope",
 "TARGETS = "+JSON.stringify([oldT]),"TARGETS = "+JSON.stringify([target]));
runner=replace(runner,"actual236repair03_custody_label","Pinned historical52 identities plus actual234repair01,235,236repair01 custody","Pinned historical52 identities plus actual234repair01,235,236repair03 custody");
const runnerPin=put("HOSTED_RUNNER.py",runner),runnerChanges=copy(changes);changes.length=0;
let workflow=F["draft/HOSTED_WORKFLOW.yml.txt"];
workflow=replace(workflow,"current_runner_hash",pin(F["draft/HOSTED_RUNNER.py.txt"]).sha256,runnerPin.sha256,2);
workflow=replace(workflow,"actual55_identity_bytes_sha",
 'assert len(custody)==53860 and hashlib.sha256(custody).hexdigest()=="c2ed72a5a5f35ed0f20cea72efc669e1c43b01fbfb3e459f51757f9043d67a95"',
 'assert len(custody)=='+identityPin.bytes+' and hashlib.sha256(custody).hexdigest()=="'+identityPin.sha256+'"');
workflow=replace(workflow,"actual39_provider_human_label","with admitted228 reuse","with39 admitted providers");
const workflowPin=put("HOSTED_WORKFLOW.yml.txt",workflow),workflowChanges=copy(changes);
const pendingDelta={schema:"p196-237-pending-to-final-controller-delta-v1",status:"DISABLED_SOURCE_ONLY_ADAPTER",
 baseline_runner:pin(F["draft/HOSTED_RUNNER.py.txt"]),baseline_workflow:pin(F["draft/HOSTED_WORKFLOW.yml.txt"]),current_runner:runnerPin,current_workflow:workflowPin,
 runner_groups:runnerChanges,workflow_groups:workflowChanges,whole_forward_and_inverse_required:true,engine_resources_parser_helpers_unchanged:true};
put("EXACT_PENDING_FINAL_CONTROLLER_DELTA.json",json(pendingDelta));
const fullRunnerGroups=copy(oldD.runner_groups);
fullRunnerGroups.find(g=>g.label==="sole_source_and_full_literal_query_spec").after="TARGETS = "+JSON.stringify([target]);
fullRunnerGroups.find(g=>g.label==="custody_diagnostic_label").after="Pinned historical52 identities plus actual234repair01,235,236repair03 custody";
fullRunnerGroups.push(runnerChanges[0]);
const fullWorkflowGroups=copy(oldD.workflow_groups);
for(const group of fullWorkflowGroups)for(const e of group.edits)e.after=e.after.split(pin(F["draft/HOSTED_RUNNER.py.txt"]).sha256).join(runnerPin.sha256);
fullWorkflowGroups.push({label:"actual55_identity_binding",edits:[workflowChanges[1]]},{label:"actual39_provider_human_label",edits:[workflowChanges[2]]});
put("EXACT_CONTROLLER_DELTA.json",json({
 schema:"p196-237-actual234repair01-to-current-controller-delta-v1",status:"DISABLED_PENDING_GENUINE_CURRENT_CONTROL_REVIEW",
 actual_baseline:copy(oldTemplate.executed_baseline),baseline_runner:pin(F["baseline/HOSTED_RUNNER.py"]),baseline_workflow:pin(F["baseline/HOSTED_WORKFLOW.yml.txt"]),
 current_runner:runnerPin,current_workflow:workflowPin,runner_groups:fullRunnerGroups,workflow_groups:fullWorkflowGroups,
 whole_forward_and_inverse_required:true,baseline_success_is_actual:true,pending119_suite_repeated:false,source108_suite_repeated:false,
 limits_parser_native_engine_default_replay_full_literal_audit_helpers_finalization_unchanged:true
}));
put("accepted236/ROOT_COMPONENT_ADMISSION.json",accepted.admission.text);
put("accepted236/OBJECT_TRANSPORT.json",accepted.transport.text);
put("accepted236/LEAN_VERIFICATION.redacted.json",accepted.receipt.text);
put("accepted236/source/OneEightLow111ThirteenSevenContraction.lean.txt",accepted.source.text);
put("accepted236/UNIQUE_RUN_COST.json",json(A.current_root_unique_cost));
put("BASELINE_ACTUAL_CONTROL_BINDINGS.json",json(oldTemplate.executed_baseline));
const sourcePin=pin(F["source/OneEightLow111ThirteenCompleteSuccessor.lean.txt"]),auditPin=pin(F["source/OneEightLow111ThirteenCompleteSuccessorAudit.lean.txt"]);
const actualClosure={
 schema:"p196-source237-actual-direct-suppliers-v1",status:"ALL_THREE_ORIGINAL_OBJECTS_ADMITTED_TARGET237_UNRUN",source:sourcePin,full_audit:auditPin,
 source_peer:{publication:"bb7822e90ea152dd88bb5b2ef5ad9ed4829261fa",...pin(F["source_peer/ROOT_SOURCE_REVIEW.json"]),retained_comparisons:108,retained_assessments:22,rerun:false},
 suppliers:M.objects.slice(-3).map(row=>({module:row.module,expected_object:row.expected_object,admission:row.admission,imports:M.accepted_imports[row.module]})),
 source_headers_and_public_contracts_from_prior_repairs_preserved:true,
 historical_failed236_sources_and_missing_supplier_observations_retained_in_pending52:true,
 current_provider_objects_reconstructed_or_decoded:false,new_target_admission:false
};
put("ACTUAL_SUPPLIER_CLOSURE.json",json(actualClosure));
const accounting={
 schema:"p196-sole237-current-preparation-accounting-v1",status:"ROOT_OBSERVATION_ONLY_FRESH_OPERATIVE_LEDGER_REQUIRED",
 latest_reported_known_lower_bound_seconds:P.latest_known_lower_bound_seconds,prior_consumed_seconds:null,all_column50_seconds:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED",
 historical_pending_accounting:{path:"history/pending237/CURRENT_PREPARATION_ACCOUNTING.json",...pin(F["CURRENT_PREPARATION_ACCOUNTING.json"]),unchanged:true},
 actual_latest_unique_event:copy(A.current_root_unique_cost),actual_latest_admission:origin(accepted.admission),
 exact_total_seconds:null,fresh_operative_ledger:null,new_cost_added_by_preparation:false,preparation_native_seconds:0,preparation_provider_seconds:0,
 retained236_failures:[
 {scope:"original236",publication:"8e10f0807c7450d084ea6a4e0534f39c4ca07383",whole_wrapper_seconds:"30.758123839",already_in_current_Root_lower:true,not_added_again:true,admitted:false},
 {scope:"236repair01",publication:"41635c2ef313cde03c3a017299259c499075fc77",root:"research/checkpoints/original-native236r1-full-failure",whole_wrapper_seconds:"40.322686299",already_in_current_Root_lower:true,not_added_again:true,admitted:false},
 {scope:"236repair02",publication:"0289b66238669759f003cee750fb5cda50957b7d",whole_wrapper_seconds:"36.502199736",already_in_current_Root_lower:true,not_added_again:true,admitted:false}],
 qualification:"All earlier costs and pending-at-that-time observations remain immutable history. The current known lower bound is authenticated by the actual236repair03 Root unique-cost receipt and is not summed again. Fresh Root activation must bind every later event; exact total remains null and70705 remainder UNQUANTIFIED."
};
put("CURRENT_PREPARATION_ACCOUNTING.json",json(accounting));
const template=copy(oldTemplate);
template.status="DISABLED_ALL39_PROVIDERS_ADMITTED_GENUINE_CURRENT_CONTROL_PEER_AND_FRESH_ROOT797_REQUIRED";
template.approved_runner_sha256=runnerPin.sha256;template.approved_workflow_sha256=workflowPin.sha256;template.physical_custody_sha256=identityPin.sha256;template.closed_manifest_pin=[manifestPin.bytes,manifestPin.sha256];
delete template.unresolved_supplier;
template.current_accepted_supplier=admitted.admission;
template.latest_root_accounting_observation={known_lower_bound_seconds:P.latest_known_lower_bound_seconds,exact_total:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED",current_accounting:pin(files["CURRENT_PREPARATION_ACCOUNTING.json"]),operative_ledger:null};
template.prior_accounting.historical_evidence.push({kind:"actual236repair03_original_generated_supplier_admitted",publication:P.supplier_publication,root_admission:origin(accepted.admission),complete_public_receipt:origin(accepted.receipt),whole_wrapper_seconds:A.cost.actual_whole_wrapper_seconds,already_counted_once:true,reported_known_lower_bound_seconds:P.latest_known_lower_bound_seconds,no_cost_added_here:true});
template.required_current_control_review={reviewer:"cap_continuation",pin:null,operative_alias:P.root+"/CURRENT_CONTROL_REVIEW.json",same_complete_body_at_alias_required:true,Root_must_materialize_before_activation:true};
template.qualification="Disabled sole237 template only. The exact39-provider closure is now admitted, but current independent control review, real Root797 task/fence/expiry, deduplication, reviewed preparation and current operative accounting remain mandatory. No ACTIVATION.json is created.";
const templatePin=put("ACTIVATION.TEMPLATE.json",json(template));
put("QUERY_INVENTORY.json",json({
 schema:"p196-sole237-native-query-inventory-v1",module:P.module,
 compile_gate:"Strict native compile of exact14965-byte source; two ordered outputs.",
 default_replay_gate:"Default checker replay of the one exact generated object; no provider replay.",
 full_literal_audit_gate:"Complete27974-byte original17 literal audit with26 expanded definitions; two ordered outputs.",
 source_pin:sourcePin,audit_pin:auditPin,source_commands:target.source_commands,source_queries:target.source_queries,audit_commands:target.audit_commands,audit_queries:target.audit_queries,
 source_output_count:2,audit_output_count:2,total_ordered_outputs:4,literal_declarations:1,public_arity:17,full_literal_arity:17,
 allowed_axioms:["propext","Classical.choice","Quot.sound"],forbidden_axioms:["sorryAx"],interface_weakening:false
}));
const inputs={
 schema:"p196-sole237-final-current-native-input-bindings-v1",status:"DISABLED_GENUINE_CURRENT_CONTROL_PEER_AND_FRESH_ROOT_AUTHORITY_REQUIRED",repository:"taco-jpg/p196-algorithm",
 proposed_root:P.root,proposed_workflow:P.workflow,scope_id:"237",native_result_schema:"p196-thirteen-complete-successor-native237-result-v1",
 native_result_relative_path:"evidence/LEAN_VERIFICATION.json",artifact_name_pattern:"p196-thirteen-complete-successor-core-native-{run_id}-{run_attempt}",
 pins:{},pin_paths:{},ordered_targets:[target],
 source_scope:{module:P.module,public_arity:17,full_literal_arity:17,expanded_definitions:26,source_queries:2,audit_queries:2,source_status:"SOURCE_REVIEWED_UNCOMPILED_UNADMITTED"},
 provider_selection:{selected39:copy(M.required_topological_order),original36_rows_unchanged:true,pending38_rows_unchanged:true,historical55:55,encoded_parts:92,decoded_bytes:88785968,direct_imports:copy(target.source_imports),target_is_provider:false,provider_execution:0,physical_cache_claim:false},
 count_joins:{historical:55,selected:39,carriers:39,restored:39,finalized:39,authority:39},
 resources:copy(baseI.resources),runner_budget_seconds:750,final_reserve_seconds:30,job_minutes:14,step_minutes:13,runtime:copy(baseI.runtime),
 reused_control_baseline:copy(oldTemplate.executed_baseline),
 reused_source_peer:actualClosure.source_peer,
 shared_failure_hook:copy(baseI.shared_failure_hook),approved_public_evidence_helper:copy(baseI.approved_public_evidence_helper),bootstrap_retry_qualification:baseI.bootstrap_retry_qualification,
 accounting:{current_observation:pin(files["CURRENT_PREPARATION_ACCOUNTING.json"]),known_lower_bound_seconds:P.latest_known_lower_bound_seconds,exact_total:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED",operative_ledger:null},
 authority:{current_control_peer:null,approved_task_id:null,task:null,fence:null,expiresAt:null,activation_id:null,reviewed_preparation_commit:null,operative_ledger:null,required_peer_alias:P.root+"/CURRENT_CONTROL_REVIEW.json",enabled:false},
 required_actual_actor:{owner:"bowen",agentNumber:797,task:null,fence:null,expiresAt:null},execution:copy(baseI.execution),
 qualification:"Final custody closes only the missing236 supplier from the immutable52-body pending draft. Source237/full17 audit and108/22 source review remain exact. Actual234repair01 is the three-gate engine baseline. No historical source/control suite, native/provider/helper execution, physical restoration, executor probe, or ref mutation is performed."
};
const mappings={runner:"HOSTED_RUNNER.py",workflow:"HOSTED_WORKFLOW.yml.txt",activation_template:"ACTIVATION.TEMPLATE.json",identity55:"ACCEPTED_OBJECT_IDENTITIES_55.json",closed39:"CLOSED_ACCEPTED_OBJECT_MANIFEST.json",closure_graph:"SOURCE_IMPORT_CLOSURE.json",target:"TARGET_SPECIFICATION.json",source:"source/OneEightLow111ThirteenCompleteSuccessor.lean.txt",full_literal_audit:"source/OneEightLow111ThirteenCompleteSuccessorAudit.lean.txt",source_peer:"source_peer/ROOT_SOURCE_REVIEW.json",standard_library:"STANDARD_LIBRARY_PINS.json",public_evidence_helper:"PUBLIC_EVIDENCE_EXPORT.py.txt",current_accounting:"CURRENT_PREPARATION_ACCOUNTING.json",actual_supplier_closure:"ACTUAL_SUPPLIER_CLOSURE.json",query_inventory:"QUERY_INVENTORY.json",exact_controller_delta:"EXACT_CONTROLLER_DELTA.json",pending_final_delta:"EXACT_PENDING_FINAL_CONTROLLER_DELTA.json",baseline_actual:"BASELINE_ACTUAL_CONTROL_BINDINGS.json",supplier236_admission:"accepted236/ROOT_COMPONENT_ADMISSION.json",supplier236_receipt:"accepted236/LEAN_VERIFICATION.redacted.json",supplier236_transport:"accepted236/OBJECT_TRANSPORT.json",supplier236_source:"accepted236/source/OneEightLow111ThirteenSevenContraction.lean.txt",supplier236_audit:"supplier236/FULL_AUDIT_UNADMITTED.lean.txt"};
const reusedPaths=Object.keys(F).filter(p=>p.startsWith("baseline/")||p.startsWith("source/")||p.startsWith("source_peer/")||p.startsWith("supplier234/")||p.startsWith("supplier235/")||p==="supplier236/FULL_AUDIT_UNADMITTED.lean.txt"||p==="STANDARD_LIBRARY_PINS.json"||p==="PUBLIC_EVIDENCE_EXPORT.py.txt");
for(const[k,p]of Object.entries(mappings)){const raw=files[p]??F[p];if(typeof raw!=="string")throw new Error("Missing mapping "+p);inputs.pins[k]=pin(raw);inputs.pin_paths[k]=p;}
put("INPUT_BINDINGS.json",json(inputs));
put("ROOT_ACTIVATION_REQUIREMENTS.json",json({
 schema:"p196-sole237-root-activation-requirements-v1",enabled:false,current_control_review:null,required_review_alias:P.root+"/CURRENT_CONTROL_REVIEW.json",
 actual_same_complete_peer_body_at_alias_required:true,all_template_null_authority_fields_must_be_legitimately_supplied_by_Root:true,
 original_provider_object_reuse_only:true,no_provider_compile_replay:true,source237_accepted_before_run:false,
 latest_known_lower_bound_is_observation_only:P.latest_known_lower_bound_seconds,
 preserve_all_prior_failures_and70705_unknown:true,Root_alone_publishes_claims_and_activates:true,no_actual_ACTIVATION_json_created:true
}));
put("AUTHOR_HISTORY.json",json({
 schema:"p196-237-finalization-author-history-v1",pending52_preserved_unchanged:true,
 pending_descriptor:pending.descriptor,pending_carrier:pending.carrier,pending_readback:pending.readback,
 pending_author_comparisons:119,pending_author_assessments:12,pending_suite_rerun:false,source108_22_suite_rerun:false,
 original_missing236repair01_observation_retained:true,failed236_repair01_and_repair02_not_admitted:true,only_actual236repair03_supplies_object:true,
 current_author:"audit_existing",pending_author:"uniform_gluing",source_author:"uniform_gluing",genuine_source_reviewer:"Root",current_control_reviewer:"cap_continuation",
 current_observer_history:observerHistory,
 former_placeholder_constants_replaced_only_after_actual_admission:true,
 execution:{native:0,provider_compile:0,provider_replay:0,provider_decode_restore:0,helper:0,controller:0,old_suite:0,probe:0,ref_mutation:0}
}));
return {files,reusedPaths,model:{identity:I,manifest:M,graph:G,target,inputs,template,actualClosure,accounting},pins:{runner:runnerPin,workflow:workflowPin,identity:identityPin,manifest:manifestPin,template:templatePin},pendingDelta,fullRunnerGroups,fullWorkflowGroups};
