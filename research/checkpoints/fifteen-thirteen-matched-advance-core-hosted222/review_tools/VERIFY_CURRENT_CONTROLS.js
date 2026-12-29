
function verifySole222Adapter(f,b,H){
 const checks=[],ok=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})}),same=(a,c)=>H.canon(a)===H.canon(c);
 const delta=JSON.parse(f["EXACT_CONTROLLER_DELTA.json"]);
 const apply=new Function(f["review_tools/APPLY_EXACT_SPANS.js"]+"\nreturn apply;")();
 const M=new Function(f["review_tools/METADATA_ADAPTER.js"]+"\nreturn createMetadataTools;")()(H);
 ok("five_runner_groups",delta.runner.groups.length===5);
 ok("five_workflow_groups",delta.workflow.groups.length===5);
 ok("whole_runner_forward",apply(b["HOSTED_RUNNER.py"],delta.runner.groups)===f["HOSTED_RUNNER.py"]);
 ok("whole_runner_inverse",apply(f["HOSTED_RUNNER.py"],delta.runner.groups,true)===b["HOSTED_RUNNER.py"]);
 ok("whole_workflow_forward",apply(b["HOSTED_WORKFLOW.yml.txt"],delta.workflow.groups)===f["HOSTED_WORKFLOW.yml.txt"]);
 ok("whole_workflow_inverse",apply(f["HOSTED_WORKFLOW.yml.txt"],delta.workflow.groups,true)===b["HOSTED_WORKFLOW.yml.txt"]);
 for(const[p,d]of Object.entries(delta.metadata)){
  ok("metadata_forward_"+p,M.apply(b[p],d.operations,d.after_key_order_shape)===f[p]);
  ok("metadata_inverse_"+p,M.apply(f[p],d.operations,d.before_key_order_shape,true)===b[p]);
  ok("metadata_before_pin_"+p,same(H.fingerprint(b[p]),d.before));
  ok("metadata_after_pin_"+p,same(H.fingerprint(f[p]),d.after));
 }
 function jsonArray(raw,name){
  const at=raw.indexOf(name+" = [");if(at<0)throw Error("array "+name);
  let i=at+name.length+3,start=i,d=0,quoted=false,escape=false;
  for(;i<raw.length;i++){const c=raw[i];if(quoted){if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quoted=false;continue;}if(c==='"'){quoted=true;continue;}if(c==="[")d++;if(c==="]"){d--;if(d===0)return JSON.parse(raw.slice(start,i+1));}}
  throw Error("unclosed array");
 }
 const runner=f["HOSTED_RUNNER.py"],workflow=f["HOSTED_WORKFLOW.yml.txt"],targets=jsonArray(runner,"TARGETS"),selected=jsonArray(runner,"SELECTED_PROVIDERS");
 const graph=JSON.parse(f["SOURCE_IMPORT_CLOSURE.json"]),closed=JSON.parse(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),oldClosed=JSON.parse(b["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),identity=JSON.parse(f["ACCEPTED_OBJECT_IDENTITIES_49.json"]),std=JSON.parse(f["STANDARD_LIBRARY_PINS.json"]);
 const t=targets[0],template=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),input=JSON.parse(f["INPUT_BINDINGS.json"]),history=JSON.parse(f["PRESERVED_HISTORY.json"]);
 ok("sole222_target",targets.length===1&&t.module==="OneEightLow111FifteenThirteenMatchedAdvance");
 ok("one_full18_literal",t.literal_declarations===1&&same(input.source_scope.public_arities,[18])&&same(input.source_scope.full_literal_arities,[18]));
 ok("source_commands2",t.source_commands.length===2&&t.source_queries.length===2);
 ok("full_literal_commands2",t.audit_commands.length===2&&t.audit_queries.length===2);
 const source=f["source/"+t.module+".lean.txt"],audit=f["source/"+t.module+"Audit.lean.txt"];
 const commands=s=>s.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l));
 const imports=s=>Array.from(s.matchAll(/^import ([A-Za-z0-9_.]+)/gm)).map(x=>x[1]);
 ok("whole_original_source_pin",H.fingerprint(source).git_blob_sha1==="4cfecea07fd82163b33beb07fff93049804871a3");
 ok("whole_original_literal_pin",H.fingerprint(audit).git_blob_sha1==="a5f60b54960e8b36ac870bd25ac92274f82aca85");
 ok("source_commands_exact",same(commands(source),t.source_commands));
 ok("audit_commands_exact",same(commands(audit),t.audit_commands));
 ok("source_imports_exact",same(imports(source),t.source_imports));
 ok("audit_imports_exact",same(imports(audit),t.audit_imports));
 const qualified=(cmd,module)=>{const c=cmd.startsWith("#check ")?"check":"axioms";return[c,"P196.Research."+module+"."+cmd.slice(cmd.lastIndexOf(" ")+1)];};
 ok("qualified_source_outputs",same(t.source_commands.map(c=>qualified(c,t.module)),t.source_queries));
 ok("qualified_literal_outputs",same(t.audit_commands.map(c=>qualified(c,t.module+"LiteralAudit")),t.audit_queries));
 ok("source2_literal2_total4",input.source_scope.ordered_outputs===4);
 ok("wrapper_excluded",input.source_scope.wrapper26_selected===false&&!targets.some(x=>x.module.includes("Q4")));
 ok("source_handoff_exact",H.fingerprint(f["reference/source_peer/SOURCE_HANDOFF.json"]).git_blob_sha1===t.source_origin_handoff);
 ok("source_peer_exact",H.fingerprint(f["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1===t.source_review_blob);
 ok("genuine_source_peer123_14",JSON.parse(f["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]).current_independent_checks.pass===123&&JSON.parse(f["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]).manual_assessments.length===14);
 ok("Root_published_source_peer",t.source_review_commit==="56cd0d8694919110dd545994d3e47902ba8276ed");
 ok("selected47",selected.length===47&&new Set(selected).size===47);
 ok("recorded49",identity.objects.length===49);
 ok("carrier47",closed.objects.length===47);
 ok("parts95",closed.objects.reduce((n,o)=>n+o.parts.length,0)===95);
 ok("all47_carrier_rows_exact",same(closed.objects,oldClosed.objects));
 ok("all49_original_identity_bytes_exact",f["ACCEPTED_OBJECT_IDENTITIES_49.json"]===b["ACCEPTED_OBJECT_IDENTITIES_49.json"]);
 ok("standard1471",std.files.length===1471);
 ok("whole_standard_pins_exact",f["STANDARD_LIBRARY_PINS.json"]===b["STANDARD_LIBRARY_PINS.json"]);
 ok("accepted_import_graph_exact",same(closed.accepted_imports,oldClosed.accepted_imports));
 ok("fixed_selection_exact",same(selected,jsonArray(b["HOSTED_RUNNER.py"],"SELECTED_PROVIDERS")));
 ok("graph_order_same47",same(graph.topological_order,selected));
 ok("direct_imports_same197_207",same(graph.direct_imports,t.source_imports));
 const visited=new Set(),active=new Set();
 function visit(n){if(n==="Std")return;if(visited.has(n))return;if(active.has(n))throw Error("cyclic graph");active.add(n);const ds=graph.accepted_imports[n];if(!Array.isArray(ds))throw Error("missing dependency "+n);for(const d of ds)visit(d);active.delete(n);visited.add(n);}
 for(const n of t.source_imports)visit(n);
 ok("minimal_same47_closure",same([...visited].sort(),[...selected].sort()));
 ok("no_target_supplied_as_provider",!selected.includes(t.module)&&!closed.objects.some(x=>x.module===t.module));
 ok("closed_manifest_target_current",same(closed.target_order,[t.module]));
 ok("manifest_graph_pin",same(closed.provenance.graph,H.fingerprint(f["SOURCE_IMPORT_CLOSURE.json"])));
 ok("closure_unresolved_empty",closed.complete===true&&same(closed.unresolved,[])&&closed.activation_enabled===false);
 for(const [id,token]of [
 ["recorded_count_gate",'len(recorded) == 49'],
 ["selected_count_gate",'len(SELECTED_PROVIDERS) == 47'],
 ["carrier_count_gate",'len(carriers) == 47'],
 ["restored_count_gate",'len(self.provider_paths) == 47'],
 ["final_count_gate",'len(self.report["restored_accepted_objects"]) == 47'],
 ["grant_count_gate",'"accepted_modules": 47']])ok(id,runner.includes(token)&&b["HOSTED_RUNNER.py"].includes(token));
 const sameFiles=["PUBLIC_EVIDENCE_EXPORT.py","reference/SHARED_LEAF_FAILURE_EXCERPT.py","reference/approved_helper/ROOT_INDEPENDENT_HELPER_REVIEW.json","accepted207/ROOT_COMPONENT_ADMISSION.json","accepted207/LEAN_VERIFICATION.redacted.json","accepted207/OBJECT_TRANSPORT.json","accepted207/PROVIDER_CARRIER_DATA_BINDING.json","accepted207/source/OneEightLow111FifteenNineRepeatLower.lean.txt","history/actual215/ORIGINAL_FAILED_CONTROL_RECEIPT.json","history/actual215/ROOT_COUNT_CORRECTION_REVIEW.json"];
 for(const p of sameFiles)ok("unchanged_raw_body_"+p,f[p]===b[p]);
 const oldInput=JSON.parse(b["INPUT_BINDINGS.json"]);
 for(const k of ["resources","runtime","runner_budget_seconds","final_reserve_seconds","job_minutes","shared_failure_hook"])ok("unchanged_"+k,same(input[k],oldInput[k]));
 ok("native600_wall600_limits",input.resources.cpu_seconds===600&&input.resources.wall_seconds===600&&input.resources.memory_bytes===8589934592&&input.resources.stack_bytes===67108864&&input.resources.cpu_count===1);
 ok("limits_threeway_join",same(template.limits,input.resources)&&runner.includes('"cpu_seconds": 600')&&runner.includes('"wall_seconds": 600'));
 ok("budget750_reserve30_job14",input.runner_budget_seconds===750&&input.final_reserve_seconds===30&&input.job_minutes===14);
 ok("workflow_pins_runner_twice",workflow.split(H.fingerprint(runner).sha256).length-1===2);
 ok("workflow_only_new_activation_path",workflow.includes(input.proposed_root+"/ACTIVATION.json")&&!workflow.includes("hosted219"));
 ok("current_packet_root",runner.includes('PACKET = "'+input.proposed_root+'"'));
 ok("current_result_scope",runner.includes(input.native_result_schema));
 ok("current_pass_and_authority_labels",(runner.match(/FIFTEEN_THIRTEEN_MATCHED_ADVANCE_CORE/g)||[]).length===2);
 ok("disabled_boolean_and_status",template.enabled===false&&template.status==="DISABLED_SOLE222_PROVIDER_COMPLETE_PENDING_CURRENT_REVIEW_AND_AUTHORITY");
 for(const k of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"])ok("fresh_template_"+k,template[k]===null);
 for(const k of ["task","grant","activation_id","current_control_review"])ok("fresh_input_authority_"+k,input.authority[k]===null);
 ok("fresh_ledger_still_null",template.prior_accounting.all_column50_known_lower_bound_seconds===null&&input.accounting.fresh_activation_known_lower_bound===null);
 ok("exact_total_null_unknown_retained",template.prior_accounting.prior_consumed_seconds===null&&template.prior_accounting.all_column50_seconds===null&&template.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&template.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
 ok("no_enabled_activation_or_review_file",!Object.hasOwn(f,"ACTIVATION.json")&&!Object.hasOwn(f,"CURRENT_CONTROL_REVIEW.json"));
 const pinPaths={runner:"HOSTED_RUNNER.py",workflow:"HOSTED_WORKFLOW.yml.txt",activation_template:"ACTIVATION.TEMPLATE.json",source:"source/"+t.module+".lean.txt",full_literal_audit:"source/"+t.module+"Audit.lean.txt",identity49:"ACCEPTED_OBJECT_IDENTITIES_49.json",closed47:"CLOSED_ACCEPTED_OBJECT_MANIFEST.json",closure_graph:"SOURCE_IMPORT_CLOSURE.json",standard_library:"STANDARD_LIBRARY_PINS.json",current_source_peer:"reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json",source_peer_descriptor:"reference/source_peer/PEER_COMPLETE.json",source_peer_readback:"reference/source_peer/PEER_READBACK.json",source_handoff:"reference/source_peer/SOURCE_HANDOFF.json"};
 for(const[k,p]of Object.entries(pinPaths))ok("current_input_pin_"+k,same(input.pins[k],H.fingerprint(f[p])));
 ok("template_runner_pin",template.approved_runner_sha256===H.fingerprint(runner).sha256);
 ok("template_workflow_pin",template.approved_workflow_sha256===H.fingerprint(workflow).sha256);
 ok("template_closed_pin",same(template.closed_manifest_pin,[H.fingerprint(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,H.fingerprint(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
 const oldHistory=JSON.parse(b["PRESERVED_HISTORY.json"]);
 ok("all_prior_history_events_exact",same(history.events.slice(0,oldHistory.events.length),oldHistory.events));
 ok("three_new_closed_history_events",history.events.length===oldHistory.events.length+3);
 ok("latest_lower_5133_observation_only",history.latest_observation.known_lower_bound_seconds==="5133.1741063019926"&&history.latest_observation.fresh_activation_known_lower_bound_seconds===null&&input.accounting.latest_observed_known_lower_bound==="5133.1741063019926");
 ok("same_whole_history_in_template",same(template.prior_accounting.historical_evidence,history.events));
 ok("all_actual_costs_once",history.events.slice(-3).every(x=>x.already_counted_once===true));
 ok("actual218_cost_bound",history.events.at(-3).actual_added_seconds===JSON.parse(f["history/actual218/ROOT_COMPONENT_ADMISSION.json"]).cost.actual_whole_wrapper_seconds);
 ok("actual219_cost_bound",history.events.at(-2).actual_added_seconds===JSON.parse(f["reference/baseline219/ROOT_COMPONENT_ADMISSION.json"]).cost.actual_whole_wrapper_seconds);
 ok("actual220_Root_report_truthful",history.events.at(-1).actual_added_seconds==="53.719123895"&&history.events.at(-1).commit==="3228685861f51a3a3409685dae7ce69ced461c80"&&history.events.at(-1).authority.includes("no raw220 receipt"));
 const actual219=JSON.parse(f["reference/baseline219/ROOT_COMPONENT_ADMISSION.json"]);
 ok("actual219_admitted_baseline",actual219.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&actual219.module==="OneEightLow111FifteenSixteenFirstReturn");
 ok("actual219_output_not_replayed",!selected.includes(actual219.module)&&t.module!==actual219.module);
 ok("no_current_execution_claim",Object.values(input.execution).every(x=>x===0)&&Object.values(delta.executions).every(x=>x===0));
 return {schema:"p196-sole222-current-author-control-checks-v1",status:"DISABLED_DATA_ONLY_ROOT_REVIEW_REQUIRED",pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,checks,runner:H.fingerprint(runner),workflow:H.fingerprint(workflow),provider_counts:{selected:47,recorded:49,parts:95,standard:1471},qualification:"Current narrow adapter DATA checks only. No source proof suite, prior604/123 suite, native/controller/helper/provider operation or environment probe."};
}
