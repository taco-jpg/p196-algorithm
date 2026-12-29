function verifyFinal236Binding(f,H){
 const checks=[],j=p=>JSON.parse(f[p]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=H.fingerprint;
 function c(id,pass,data){checks.push({id,pass:!!pass,...(data===undefined?{}:{data})});}
 function exactPin(p,expected,id){c(id,eq(pin(f[p]),expected),{path:p});}
 const C=j("CURRENT_BINDING_CONFIG.json"),d=j("EXACT_CONTROLLER_DELTA.json"),md=j("EXACT_METADATA_DELTA.json"),i=j("INPUT_BINDINGS.json"),t=j("ACTIVATION.TEMPLATE.json"),s=j("CURRENT_SOURCE_AUTHORITY.json"),a=j("CURRENT_PREPARATION_ACCOUNTING.json"),failure=j("ORIGINAL236_FAILURE_CLOSURE.REQUIRED.json");
 const hp="history/frozen_first236r1/",oldRunner=f[hp+"HOSTED_RUNNER.py"],newRunner=f["HOSTED_RUNNER.py"],oldWorkflow=f[hp+"HOSTED_WORKFLOW.yml.txt"];
 c("one_current_runner_group",d.runner_groups.length===1);c("one_current_workflow_group",d.workflow_groups.length===1&&d.workflow_groups[0].occurrences===2);
 for(const[p,old,groups]of[["HOSTED_RUNNER.py",oldRunner,d.runner_groups],["HOSTED_WORKFLOW.yml.txt",oldWorkflow,d.workflow_groups]]){
 let raw=f[p];for(const g of [...groups].reverse()){c("inverse_count:"+p+":"+g.id,raw.split(g.after).length-1===g.occurrences);raw=raw.split(g.after).join(g.before);}c("whole_inverse:"+p,raw===old);
 let forward=old;for(const g of groups)forward=forward.split(g.before).join(g.after);c("whole_forward:"+p,forward===f[p]);
 }
 c("all_executable_functions_exact",newRunner.replace(/^TARGETS = .+$/m,"TARGETS = OMITTED")===oldRunner.replace(/^TARGETS = .+$/m,"TARGETS = OMITTED"));
 c("workflow_only_hash_delta",oldWorkflow.split(pin(oldRunner).sha256).join(pin(newRunner).sha256)===f["HOSTED_WORKFLOW.yml.txt"]);
 const target=JSON.parse(newRunner.match(/^TARGETS = (.+)$/m)[1]);
 c("exact_current_ordered_target",eq(i.ordered_targets,target));c("sole_original_module",target.length===1&&target[0].module==="OneEightLow111ThirteenSevenContraction");
 exactPin("source/OneEightLow111ThirteenSevenContraction.lean.txt",C.source,"final_source_pin");
 exactPin("source/OneEightLow111ThirteenSevenContractionAudit.lean.txt",j(hp+"INPUT_BINDINGS.json").pins.full_literal_audit,"unchanged_full_audit_pin");
 c("selected_source_git",target[0].source_git_sha1===C.source.git_blob_sha1);c("selected_source_pair",eq(target[0].source_pin,[C.source.bytes,C.source.sha256]));
 c("original_failed_or_first_repair_source_not_selected",!["5de48c588e2330f21917ca02627d35c732dcf390","a9ac4fdf68b1ba98e1e8d82f3f6f8fbd52fd0300"].includes(target[0].source_git_sha1));
 exactPin("reference/final236r1/ROOT_FINAL_SOURCE_REVIEW.json",C.peer.main,"whole_genuine_final_peer");
 const peer=j("reference/final236r1/ROOT_FINAL_SOURCE_REVIEW.json");
 c("genuine_peer_status",peer.status==="PASS_SOURCE_ONLY_NATIVE_REQUIRED"&&peer.reviewer==="/root"&&peer.author==="/root/cap_continuation");
 c("genuine15_8",peer.focused_comparisons===15&&peer.failed===0&&peer.assessments.length===8);c("peer_exact_source",eq(peer.source,C.source));
 c("retained68_not_rerun",peer.retained_prior68_review.comparisons===68&&peer.retained_prior68_review.reexecuted===false);
 c("current_authority_matches",eq(s.genuine_peer,C.peer.main)&&s.current_source_comparisons===15&&s.proof_interface_assessments===8);
 c("one_private_header_not_all_headers_unchanged",s.private_header_spelling_changes===1&&s.private_binders_renamed===2&&s.all24_proof_bodies_exact&&s.other23_whole_declarations_exact);
 c("source_composite_byte_delta",s.final_delta_bytes===2&&s.source_byte_delta===36);c("source_suite_reuse_only",s.prior68_suite_runs===0&&s.current15_suite_runs===0&&s.author80_suite_runs===0);
 c("no_invented_peer_sidecars",s.peer_descriptor===null&&s.peer_readback===null&&s.peer_complete_member_index===null&&target[0].source_peer_descriptor==="");
 for(const part of ["source_commands","source_queries","audit_commands","audit_queries","literal_declarations","source_imports","audit_imports","audit_pin","audit_git_sha1"]){
 c("unchanged_target_inventory:"+part,eq(target[0][part],j(hp+"INPUT_BINDINGS.json").ordered_targets[0][part]));
 }
 c("query4_4_full17_17",target[0].source_queries.length===4&&target[0].audit_queries.length===4&&eq(i.source_scope.full_literal_arities,[17,17])&&i.source_scope.literal_declarations===2);
 const changedPins=["runner","workflow","activation_template","closure_graph","source","source_peer","source_author_handoff","source_repair_index","source_repair_readback","query_inventory","current_accounting","baseline_actual","current_source_authority","exact_current_controller_delta","original236_failure_required","source_proof_delta","original236_full_receipt","original236_raw_log","original236_unique_cost","original236_Root_intake"];
 for(const key of changedPins){c("current_binding_path:"+key,typeof i.pin_paths[key]==="string"&&typeof f[i.pin_paths[key]]==="string");exactPin(i.pin_paths[key],i.pins[key],"current_pin:"+key);}
 c("metadata_document_count",md.documents.length===10);
 function apply(raw,doc,reverse){let v=JSON.parse(raw);for(const op of reverse?[...doc.operations].reverse():doc.operations){let p=v;const present=reverse?op.before_present:op.after_present,val=reverse?op.before:op.after;if(!op.path.length){v=JSON.parse(JSON.stringify(val));continue;}for(const k of op.path.slice(0,-1))p=p[k];if(present)p[op.path.at(-1)]=JSON.parse(JSON.stringify(val));else delete p[op.path.at(-1)];}
 for(const g of doc.order_groups){let p=v;for(const k of g.path.slice(0,-1))p=p[k];const o=g.path.length?p[g.path.at(-1)]:v,n={};for(const k of reverse?g.before:g.after)n[k]=o[k];if(g.path.length)p[g.path.at(-1)]=n;else v=n;}return JSON.stringify(v,null,2)+"\n";}
 for(const doc of md.documents){exactPin(hp+doc.path,doc.before_pin,"metadata_preimage:"+doc.path);exactPin(doc.path,doc.after_pin,"metadata_current:"+doc.path);c("metadata_forward:"+doc.path,apply(f[hp+doc.path],doc,false)===f[doc.path]);c("metadata_inverse:"+doc.path,apply(f[doc.path],doc,true)===f[hp+doc.path]);}
 for(const p of ["ACCEPTED_OBJECT_IDENTITIES_52.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","STANDARD_LIBRARY_PINS.json","PUBLIC_EVIDENCE_EXPORT.py","ROOT_CURRENT_ACTOR_REQUIREMENT.json"]){c("protected_file_unchanged:"+p,eq(pin(f[p]),j(hp+"INPUT_BINDINGS.json").pins[{"ACCEPTED_OBJECT_IDENTITIES_52.json":"identity52","CLOSED_ACCEPTED_OBJECT_MANIFEST.json":"closed36","STANDARD_LIBRARY_PINS.json":"standard_library","PUBLIC_EVIDENCE_EXPORT.py":"public_evidence_helper","ROOT_CURRENT_ACTOR_REQUIREMENT.json":"actor_requirement"}[p]]));}
 const oldG=j(hp+"SOURCE_IMPORT_CLOSURE.json"),curG=j("SOURCE_IMPORT_CLOSURE.json");delete oldG.source;delete curG.source;c("entire_import_graph_except_source_exact",eq(oldG,curG));
 c("provider_counts_36_52_72",i.provider_selection.selected_count===undefined?eq(i.count_joins,j(hp+"INPUT_BINDINGS.json").count_joins):i.provider_selection.selected_count===36);
 c("all_count_joins_exact",eq(i.count_joins,j(hp+"INPUT_BINDINGS.json").count_joins));
 c("all_resources_and_runtime_exact",eq(i.resources,j(hp+"INPUT_BINDINGS.json").resources)&&eq(i.runtime,j(hp+"INPUT_BINDINGS.json").runtime));
 c("workflow_outer_limits_exact",i.job_minutes===14&&i.step_minutes===13&&i.runner_budget_seconds===750);
 c("scope_and_paths_exact",i.scope_id==="236r1"&&i.proposed_root===j(hp+"INPUT_BINDINGS.json").proposed_root&&i.proposed_workflow===j(hp+"INPUT_BINDINGS.json").proposed_workflow);
 for(const k of ["enabled","activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"]){c("fresh_template_unchanged_unset:"+k,eq(t[k],j(hp+"ACTIVATION.TEMPLATE.json")[k])&&(k==="enabled"?t[k]===false:t[k]===null));}
 for(const k of ["task","grant","activation_id","current_control_review","operative_ledger"])c("fresh_input_authority_null:"+k,i.authority[k]===null);
 c("fresh_operative_accounting_null",a.current_operative_ledger===null&&t.prior_accounting.prior_consumed_seconds===null&&t.prior_accounting.all_column50_seconds===null);
 c("current_actor_exact797",newRunner.includes('task.get("agentNumber") == 797')||newRunner.includes('task["agentNumber"] == 797'));
 c("same_object_and_strict_guards_retained",newRunner.includes("-DwarningAsError=true")&&newRunner.includes("-DautoImplicit=false")&&newRunner.includes("600")&&d.whole_forward_inverse);
 exactPin("failure/original236/LEAN_VERIFICATION.redacted.json",C.failure.receipt,"whole_opaque_original_receipt");
 exactPin("failure/original236/compile.log",C.failure.log,"whole_original_log");exactPin("failure/original236/ROOT_FAILURE_INTAKE.json",C.failure.intake,"whole_Root_intake");exactPin("failure/original236/UNIQUE_RUN_COST.json",C.failure.cost,"whole_unique_cost");
 c("raw_receipt_exact_unparsed_asset",f["failure/original236/LEAN_VERIFICATION.redacted.json"]===f["reference/final236r1/packet/reference/ORIGINAL236_PUBLIC_RECEIPT.json"]);
 const intake=j("failure/original236/ROOT_FAILURE_INTAKE.json"),cost=j("failure/original236/UNIQUE_RUN_COST.json");
 c("actual_run_job_head",intake.original_run===52566220200&&intake.original_job===162646086520&&intake.original_head==="ee97c7491c52c5e827a8f3850f8023f046caacfe");
 c("original_failure_closed_zero_admission",intake.status==="COMPLETE_ORIGINAL_FAILED_RECEIPT_ZERO_ADMISSION"&&failure.admission===false&&failure.Root_reported_source_returncode===1);
 c("original_replay_audit_unrun",failure.replay==="UNRUN_AFTER_FAILED_SOURCE"&&failure.full_literal_audit==="UNRUN_AFTER_FAILED_SOURCE");
 c("four_complete_error_locations",eq(failure.full_log_distinct_error_locations,[[109,4],[135,4],[199,5],[199,18]])&&failure.full_original_log_recovered);
 c("no_lint_disable_or_tuple_edit",failure.initial_location_description_correction.includes("private theorem header")&&s.private_header_spelling_changes===1);
 c("whole_charge_once",cost.whole_original_charge_seconds==="30.758123839"&&cost.counted_once&&a.original236.Root_counted_once&&!a.original236.added_again_by_this_preparation);
 c("leaf_included_not_added",cost.leaf_seconds_included_not_added==="4.969645132"&&!failure.leaf_added_separately&&!a.original236.leaf_seconds_added);
 c("positive_DATA_separate",cost.data_recovery_transport_seconds_separate==="0.857126432"&&failure.DATA_transport_seconds_separate==="0.857126432");
 const ns=x=>{const [n,d=""]=x.split(".");return BigInt(n)*1000000000n+BigInt((d+"000000000").slice(0,9));};
 c("unique_cost_exact_decimal_join",ns(cost.known_lower_before)+ns(cost.whole_original_charge_seconds)===ns(cost.known_lower_after));
 c("lower_bound_observation7638",a.known_lower_bound_seconds===cost.known_lower_after&&a.known_lower_bound_seconds==="7638.6378165889926");
 c("permanent_unknown_retained",a.exact_total_seconds===null&&a.old70705==="INTERRUPTED_UNKNOWN"&&a.unknown_remainder==="UNQUANTIFIED");
 c("resolved_failure_pin_template",eq(t.original236_failure_closure_pin,pin(f["ORIGINAL236_FAILURE_CLOSURE.REQUIRED.json"]))&&t.required_original236_receipt_before_activation===true);
 c("resolved_failure_pin_input",eq(i.authority.original236_failure_closure,pin(f["ORIGINAL236_FAILURE_CLOSURE.REQUIRED.json"]))&&i.authority.original236_complete_failure_required===true);
 c("current_peer_still_required",j("CURRENT_CONTROL_REVIEW.REQUIRED.json").current_independent_control_peer===null&&j("CURRENT_CONTROL_REVIEW.REQUIRED.json").no_native_authority===true);
 c("prior_198_report_exact_preserved",typeof f[hp+"AUTHOR_CURRENT_COMPARISONS.json"]==="string"&&j(hp+"AUTHOR_CURRENT_COMPARISONS.json").failed===0);
 return{schema:"p196-final236r1-current-binding-author-data-v1",scope:"Current final source/peer/full-failure/cost binding only",checks,passed:checks.filter(z=>z.pass).length,failed:checks.filter(z=>!z.pass).length,old_suites_executed:0,source_suite:0,native:0,provider:0,controller:0,helper:0,probe:0,ref_mutation:0};
}
