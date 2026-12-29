function verify228RepairControls(files,H,applyJsonDelta){
 const checks=[],cache=new Map(),fp=s=>{if(!cache.has(s))cache.set(s,H.fingerprint(s));return cache.get(s);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p=x=>JSON.parse(files[x]);
 const add=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
 const C=p("CONFIG228R1.json"),M=p("BASELINE_ORIGINAL_BODY_MAP.json"),D=p("EXACT_CONTROLLER_DELTA.json");
 const old=path=>files[M.files[path].retained_path],oldp=path=>JSON.parse(old(path));
 const r=files["HOSTED_RUNNER.py"],w=files["HOSTED_WORKFLOW.yml.txt"],oldr=old("HOSTED_RUNNER.py"),oldw=old("HOSTED_WORKFLOW.yml.txt");
 const pinEq=(s,x)=>{const v=fp(s);return v.bytes===x.bytes&&v.sha256===x.sha256&&v.git_blob_sha1===x.git_blob_sha1;};
 add("baseline72_map_count",M.body_count===72&&Object.keys(M.files).length===72);
 for(const [path,x] of Object.entries(M.files))add("historical_body:"+path,typeof files[x.retained_path]==="string"&&pinEq(files[x.retained_path],x));
 for(const [path,x] of [
 ["reference/failed228/CURRENT_CONTROL_REVIEW.json",C.baseline.genuine_review],
 ["reference/failed228/ROOT_REVIEW_EVIDENCE.json",C.baseline.genuine_evidence],
 ["reference/failed228/ACTUAL_FAILED_ACTIVATION.json",C.baseline.failed_activation],
 ["reference/failed228/CONTROLS_COMPLETE.json",C.baseline.descriptor],
 ["reference/failed228/CONTROLS_READBACK.json",C.baseline.readback],
 ["reference/source_repair_peer/INDEPENDENT_SOURCE_DELTA_REVIEW.json",C.repair.main],
 ["reference/source_repair_peer/COMPLETE.json",C.repair.descriptor],
 ["reference/source_repair_peer/WHOLE_READBACK.json",C.repair.readback],
 ["reference/source_repair_peer/FULL_PACKET.json",C.repair.carrier],
 ["source_repair/PRIVATE_PROOF_DELTA.json",C.repair.delta],
 ["source_repair/AUTHOR_REPAIR_REPORT.json",C.repair.author_report],
 ["failure228/ACTUAL_COMPILE_FAILURE_HOOK.json",C.failure.hook]])add("authority_whole_body:"+path,pinEq(files[path],x));
 const transform=(s,ops,reverse)=>{for(const o of reverse?[...ops].reverse():ops){const a=reverse?o.after:o.before,b=reverse?o.before:o.after;add((reverse?"inverse":"forward")+"_occurrence:"+o.label,s.split(a).length-1===o.count);s=s.split(a).join(b);}return s;};
 add("runner_exact_forward",transform(oldr,D.runner_operations,false)===r);
 add("runner_exact_inverse",transform(r,D.runner_operations,true)===oldr);
 add("workflow_exact_forward",transform(oldw,D.workflow_operations,false)===w);
 add("workflow_exact_inverse",transform(w,D.workflow_operations,true)===oldw);
 add("runner_five_groups",D.runner_operations.length===5);
 add("workflow_eight_groups",D.workflow_operations.length===8);
 add("nine_metadata_groups",D.metadata.length===9);
 for(const x of D.metadata){
  add("metadata_preimage:"+x.current_path,pinEq(files[x.baseline_path],x.before));
  add("metadata_current:"+x.current_path,pinEq(files[x.current_path],x.after));
  add("metadata_forward:"+x.current_path,applyJsonDelta(files[x.baseline_path],x,false)===files[x.current_path]);
  add("metadata_inverse:"+x.current_path,applyJsonDelta(files[x.current_path],x,true)===files[x.baseline_path]);
 }
 const targets=JSON.parse(r.match(/TARGETS = (\[[\s\S]*?\])\nSTANDARD_PINS/)[1]),oldTargets=JSON.parse(oldr.match(/TARGETS = (\[[\s\S]*?\])\nSTANDARD_PINS/)[1]);
 add("sole_same_module",targets.length===1&&targets[0].module===C.module&&oldTargets.length===1&&oldTargets[0].module===C.module);
 const t=targets[0],ot=oldTargets[0],allowed=new Set(["source_origin_handoff","source_origin_commit","source_review_commit","source_prior_review_commit","source_review_blob","source_peer_descriptor","source_peer_readback","source_repair_peer_carrier","source_prior_review_blob","source_prior_peer_descriptor","source_prior_peer_readback","source_review_publication_status","source_review_scope","source_pin","source_git_sha1"]);
 for(const key of new Set([...Object.keys(t),...Object.keys(ot)]))if(!allowed.has(key))add("target_unchanged:"+key,eq(t[key],ot[key]));
 add("target_current_source_pin",eq(t.source_pin,[C.repair.source.bytes,C.repair.source.sha256])&&t.source_git_sha1===C.repair.source.git_blob_sha1);
 add("target_source_origin",t.source_origin_commit===C.repair.publication&&t.source_origin_handoff===C.repair.author_report.git_blob_sha1);
 add("target_composite_current_authority",t.source_review_blob===C.repair.main.git_blob_sha1&&t.source_peer_descriptor===C.repair.descriptor.git_blob_sha1&&t.source_peer_readback===C.repair.readback.git_blob_sha1&&t.source_repair_peer_carrier===C.repair.carrier.git_blob_sha1);
 add("target_prior_authority_exact",t.source_prior_review_commit===ot.source_review_commit&&t.source_prior_review_blob===ot.source_review_blob&&t.source_prior_peer_descriptor===ot.source_peer_descriptor&&t.source_prior_peer_readback===ot.source_peer_readback);
 add("no_invented_current_source_review_commit",!Object.prototype.hasOwnProperty.call(t,"source_review_commit")&&C.repair.Root_review_publication===null);
 add("source_whole_exact_current",pinEq(files["source/"+C.module+".lean.txt"],C.repair.source));
 add("audit_whole_exact_unchanged",pinEq(files["source/"+C.module+"Audit.lean.txt"],C.repair.audit)&&files["source/"+C.module+"Audit.lean.txt"]===old("source/"+C.module+"Audit.lean.txt"));
 add("distinct_packet_scope",r.includes('PACKET = "'+C.root+'"')&&!r.includes('PACKET = "'+C.baseline.root+'"'));
 const globals=s=>s.slice(s.indexOf("STANDARD_PINS ="),s.indexOf("class VerificationError"));
 add("full_runtime_limits_and_provider_globals_unchanged",globals(r)===globals(oldr));
 const segment=(s,start,end)=>{const i=s.indexOf(start),j=end?s.indexOf(end,i+start.length):s.length;if(i<0||j<0)throw Error("Missing source segment "+start);return s.slice(i,j);};
 for(const [name,start,end] of [
 ["closed_manifest_validator","def validate_closed_manifest(","def parse_queries("],
 ["full_paired_query_parser","def parse_queries(","class Run:"],
 ["lease_checks","    def check_lease(","    def download("],
 ["download_guards","    def download(","    def native_environment("],
 ["native_environment","    def native_environment(","    def stop_group("],
 ["cleanup_process_group","    def stop_group(","    def stage("],
 ["entire_native_stage_engine","    def stage(","    def fetch_source("],
 ["source_fetch","    def fetch_source(","    def restore_providers("],
 ["provider_restoration","    def restore_providers(","    def execute("],
 ["compile_replay_full_audit_sequence","    def execute(","    def finalize("],
 ["failure_excerpt_helper","def emit_leaf_failure_excerpt(","def emit_public_admitted_evidence("],
 ["optional_post_finalization_export","def emit_public_admitted_evidence(","def main("],
 ["entire_main_launch_finalization","def main(",null]
 ])add("unchanged_executable_segment:"+name,segment(r,start,end)===segment(oldr,start,end));
 const norm=s=>s.replaceAll("SMALL_LOW110_SURVIVOR_SUCCESSOR_REPAIR01_CORE","SMALL_LOW110_SURVIVOR_SUCCESSOR_CORE").replaceAll(C.result_schema,"p196-small-low110-survivor-successor-core-hosted-native-result-v1");
 add("whole_Run_class_only_scope_labels",norm(segment(r,"class Run:","def validate_activation("))===segment(oldr,"class Run:","def validate_activation("));
 add("whole_activation_validator_only_status_label",norm(segment(r,"def validate_activation(","def emit_leaf_failure_excerpt("))===segment(oldr,"def validate_activation(","def emit_leaf_failure_excerpt("));
 add("current797_guard_unchanged",r.includes('task["owner"] == "bowen" and task["agentNumber"] == 797')&&r.includes('task["taskId"] == activation["approved_task_id"]')&&r.includes('int(time.time() * 1000) < task["expiresAt"]'));
 add("no_new_hardcoded_fence",!r.includes('task["fence"] == 1')&&r.includes('task["fence"] >= 1'));
 add("distinct_workflow_path_root",w.includes(C.workflow)&&w.includes(C.root)&&w.includes(C.runtime_root));
 add("new_runner_two_workflow_pins",w.split(fp(r).sha256).length-1===2);
 const input=p("INPUT_BINDINGS.json"),oldInput=oldp("INPUT_BINDINGS.json"),a=p("ACTIVATION.TEMPLATE.json"),oldA=oldp("ACTIVATION.TEMPLATE.json"),q=p("QUERY_INVENTORY.json"),oldQ=oldp("QUERY_INVENTORY.json"),graph=p("SOURCE_IMPORT_CLOSURE.json"),oldG=oldp("SOURCE_IMPORT_CLOSURE.json"),closed=p("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),oldClosed=oldp("CLOSED_ACCEPTED_OBJECT_MANIFEST.json");
 add("unchanged_identity51_whole",files["ACCEPTED_OBJECT_IDENTITIES_51.json"]===old("ACCEPTED_OBJECT_IDENTITIES_51.json"));
 add("all35_provider_rows_exact",eq(closed.objects,oldClosed.objects)&&closed.objects.length===35);
 add("entire_manifest_except_graph_and_qualification",eq({...closed,provenance:null,qualification:null},{...oldClosed,provenance:null,qualification:null}));
 add("manifest_provenance_only_graph_change",eq({...closed.provenance,graph:null},{...oldClosed.provenance,graph:null}));
 add("manifest_graph_pin_current",eq(closed.provenance.graph,fp(files["SOURCE_IMPORT_CLOSURE.json"])));
 for(const key of ["direct_imports","topological_order","accepted_imports","original_selected","new_Root_admitted_provider","selected_total","total_object_bytes","encoded_parts","excluded_original_modules","excluded_historical49_modules","original_closed48","all_selected_reachable","provider_compile_replay","parent208_admission","source208","source208_imports","Root_scope_correction","reused_actual221_control_baseline","new_admitted_provider221"])add("graph_unchanged:"+key,eq(graph[key],oldG[key]));
 add("same35_topology",graph.topological_order.length===35&&new Set(graph.topological_order).size===35&&eq(graph.topological_order,input.provider_selection.selected35));
 add("same62_parts78043736_bytes",graph.encoded_parts===62&&graph.total_object_bytes===78043736&&input.provider_selection.encoded_parts===62&&input.provider_selection.total_object_bytes===78043736);
 add("target_not_provider",!graph.topological_order.includes(C.module));
 add("no_new_provider_obligation",eq(closed.unresolved,[])&&closed.activation_enabled===false&&input.provider_selection.current_physical_presence_claimed===false&&input.provider_selection.provider_compile_replay_allowed===false);
 add("whole_standard_map_unchanged",files["STANDARD_LIBRARY_PINS.json"]===old("STANDARD_LIBRARY_PINS.json"));
 for(const key of ["public_arities","full_literal_arities","literal_declarations","source_commands","source_queries","audit_commands","audit_queries","total_outputs","source_checks","source_axioms","audit_checks","audit_axioms","embedded_examples","accepted223_examples_recompiled","wrapper26_selected"])add("query_inventory_unchanged:"+key,eq(q[key],oldQ[key]));
 const commands=s=>[...s.matchAll(/^#(?:check|print axioms)\s+[^\r\n]+/gm)].map(x=>x[0]);
 add("current_source_command_bytes",eq(commands(files["source/"+C.module+".lean.txt"]),q.source_commands));
 add("current_full_audit_command_bytes",eq(commands(files["source/"+C.module+"Audit.lean.txt"]),q.audit_commands));
 add("full17_and_2_plus_2",eq(q.public_arities,[17])&&eq(q.full_literal_arities,[17])&&q.literal_declarations===1&&q.source_queries.length===2&&q.audit_queries.length===2&&q.total_outputs===4&&q.wrapper26_selected===false);
 add("all_resources_unchanged",eq(input.resources,oldInput.resources)&&eq(a.limits,oldA.limits)&&input.runner_budget_seconds===oldInput.runner_budget_seconds&&input.final_reserve_seconds===oldInput.final_reserve_seconds&&input.job_minutes===oldInput.job_minutes&&eq(input.runtime,oldInput.runtime));
 add("current_resource_profile",input.resources.cpu_seconds===600&&input.resources.wall_seconds===600&&input.resources.memory_bytes===8589934592&&input.resources.stack_bytes===67108864&&input.resources.output_file_bytes===67108864&&input.resources.cpu_count===1&&input.runner_budget_seconds===750&&input.final_reserve_seconds===30&&input.job_minutes===14);
 add("six_count_joins_unchanged",eq(input.count_joins,oldInput.count_joins)&&eq(p("COUNT_JOIN_EVIDENCE.json").counts,{historical:51,selected:35,carriers:35,restored:35,finalized:35,authority:35}));
 for(const x of p("COUNT_JOIN_EVIDENCE.json").gates)add("live_count_join:"+x.name,r.split("\n")[x.line-1]===x.text&&x.text.includes(x.selector)&&x.count===(x.name==="historical"?51:35));
 for(const [name,x] of Object.entries(input.pins)){const path=input.pin_paths[name];add("input_full_pin:"+name,typeof files[path]==="string"&&pinEq(files[path],x));}
 add("input_scope_repair_only",input.scope_id==="228r1"&&input.proposed_root===C.root&&input.proposed_workflow===C.workflow&&input.ordered_targets.length===1&&input.source_scope.current_proof_only_repair===true&&input.source_scope.public_statement_changes===0&&input.source_scope.full_audit_changes===0);
 add("all_actual_native_fields_unset",Object.values(input.authority).every(x=>x===null)&&a.enabled===false&&a.activation_id===null&&a.task===null&&a.approved_task_id===null&&a.approved_preparation_commit===null&&a.current_control_review_pin===null);
 add("fresh797_identity_without_oldf1",eq(a.required_actual_actor,{owner:"bowen",agentNumber:797,task:null,fence:null,expiresAt:null})&&eq(input.required_actual_actor,a.required_actual_actor)&&p("ROOT_CURRENT_ACTOR_REQUIREMENT.json").fence===null);
 add("dedup_checks_still_pending",a.deduplication.selected_target_scope_checked===false&&a.deduplication.no_other_selected_target_launch_active===false&&a.deduplication.no_observed_selected_target_acceptance===false&&a.deduplication.old70705_unknown_not_reinterpreted===true);
 add("current_control_files_no_enabled_grant",!Object.prototype.hasOwnProperty.call(files,"ACTIVATION.json")&&!Object.prototype.hasOwnProperty.call(files,"CURRENT_CONTROL_REVIEW.json"));
 const history=p("PRESERVED_HISTORY.json"),oldHistory=oldp("PRESERVED_HISTORY.json"),obs=p("CURRENT_ACCOUNTING_OBSERVATION.json"),fail=p("failure228/FAILED_RUN_OBSERVATION.json");
 add("all_previous_events_exact_prefix",eq(history.events.slice(0,oldHistory.events.length),oldHistory.events)&&history.events.length===oldHistory.events.length+1);
 add("all_previous_activation_events_exact_prefix",eq(a.prior_accounting.historical_evidence.slice(0,oldA.prior_accounting.historical_evidence.length),oldA.prior_accounting.historical_evidence)&&a.prior_accounting.historical_evidence.length===oldA.prior_accounting.historical_evidence.length+1);
 add("failed228_event_once_in_each_history",history.events.filter(x=>x.kind==="original228_failed_source_compile_pending_full_wrapper_receipt").length===1&&a.prior_accounting.historical_evidence.filter(x=>x.kind==="original228_failed_source_compile_pending_full_wrapper_receipt").length===1);
 add("pre_failure_lower_observation_preserved",obs.known_lower_bound_seconds==="5553.3050077439926"&&input.accounting.known_lower_bound_seconds===obs.known_lower_bound_seconds&&a.latest_root_accounting_observation.known_lower_bound_seconds===obs.known_lower_bound_seconds);
 add("operative_cost_unset_exact_unknown",a.prior_accounting.prior_consumed_seconds===null&&a.prior_accounting.all_column50_seconds===null&&a.prior_accounting.all_column50_known_lower_bound_seconds===null&&a.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&a.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
 add("failed228_not_zero_not_leaf_added",fail.actual_whole_wrapper_seconds===null&&fail.complete_native_receipt===null&&fail.cost_unknown_not_zero===true&&fail.closed_leaf_seconds==="36.694869217"&&fail.leaf_seconds_added_to_ledger===false&&obs.original228_leaf_charge_added===false);
 add("failed228_actual_fixed_identity",fail.run_id===52519490958&&fail.job_id===162485009231&&fail.artifact_id===18142699234&&fail.head==="cc543957bb4e435f6f2d833db035925b4c7f0d34");
 add("failed228_no_admission_or_later_stages",fail.compile_returncode===1&&fail.replay==="UNRUN"&&fail.full_literal_audit==="UNRUN"&&fail.component_admitted===false);
 add("raw_log_not_fabricated",fail.original_raw_log===null&&fail.hook_original_bytes_read===2621&&fail.hook_rendered_excerpt_bytes===2620&&!Object.keys(files).some(x=>/^failure228\/.*(?:compile|raw).*\.log$/i.test(x)));
 add("failed_receipt_required_before_activation",a.required_original228_receipt_before_activation.Root_binding_required===true&&a.required_original228_receipt_before_activation.raw_complete_receipt===null&&a.required_original228_receipt_before_activation.actual_full_wrapper_seconds===null&&a.required_original228_receipt_before_activation.leaf_seconds_not_added==="36.694869217");
 add("full_source_authority_composite",eq(p("COMPOSITE_SOURCE_AUTHORITY.json"),input.reused_source_peer)&&eq(input.reused_source_peer,a.reused_genuine_source_peer)&&input.reused_source_peer.native_admission===false&&input.reused_source_peer.current_private_repair.main.git_blob_sha1==="00fdf6b198a83536415891c439762330321939d4");
 add("prior116_and_current65_no_rerun",input.reused_source_peer.current_private_repair.comparisons===65&&input.reused_source_peer.current_private_repair.assessments===9&&input.reused_source_peer.source_suite_rerun===0&&input.reused_control_baseline.old1228_suite_rerun===0);
 add("helper_scope_bytes_unchanged",files["PUBLIC_EVIDENCE_EXPORT.py"]===old("PUBLIC_EVIDENCE_EXPORT.py")&&files["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]===old("reference/SHARED_LEAF_FAILURE_EXCERPT.py"));
 add("helper_scope_and_charge_no_relaxation",eq(input.shared_failure_hook,oldInput.shared_failure_hook)&&eq(input.approved_public_evidence_helper,oldInput.approved_public_evidence_helper));
 add("no_execution_actions",Object.values(input.execution).every(x=>x===0));
 return {schema:"p196-sole228r1-author-current-delta-checks-v1",status:checks.every(x=>x.pass)?"PASS_AUTHOR_DATA_ONLY_INDEPENDENT_CURRENT_REVIEW_PENDING":"FAIL",checks,comparisons:checks.length,failures:checks.filter(x=>!x.pass),native:0,controller:0,helper:0,provider:0,old_control_suites:0,source_proof_suites:0,scope:"Current authored controller delta and immutable custody only. No independent authority or native admission is claimed."};
}