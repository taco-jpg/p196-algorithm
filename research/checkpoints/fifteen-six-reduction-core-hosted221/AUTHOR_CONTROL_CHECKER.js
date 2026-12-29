function verifySole221Controls(files,H,metadataTools) {
 const observations=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,ok,detail=null)=>{observations.push({name,pass:!!ok,detail});};
 const parse=p=>JSON.parse(files[p]);
 const fingerprint=H.fingerprint;
 const baselineRunner=files["reference/baseline217/HOSTED_RUNNER.py"];
 const baselineWorkflow=files["reference/baseline217/HOSTED_WORKFLOW.yml.txt"];
 const runner=files["HOSTED_RUNNER.py"],workflow=files["HOSTED_WORKFLOW.yml.txt"];
 const delta=parse("EXACT_CONTROLLER_DELTA.json");
 function apply(raw,ops,reverse=false){let s=raw;for(const o of reverse?[...ops].reverse():ops){const a=reverse?o.after:o.before,b=reverse?o.before:o.after;const count=s.split(a).length-1;if(count!==o.count)throw Error("Span "+o.label+" expected "+o.count+" got "+count);s=s.split(a).join(b);}return s;}
 for(const [label,before,after,ops] of [["runner",baselineRunner,runner,delta.runner_operations],["workflow",baselineWorkflow,workflow,delta.workflow_operations]]){
  check(label+"_forward_whole",apply(before,ops)===after);
  check(label+"_inverse_whole",apply(after,ops,true)===before);
  for(const op of ops)check(label+"_operation_"+op.label,typeof op.before==="string"&&typeof op.after==="string"&&op.count>=1);
 }
 for(const group of delta.metadata_groups){
  check("metadata_forward_"+group.after_path,metadataTools.apply(files[group.before_path],group.operations,group.after_shape)===files[group.after_path]);
  check("metadata_inverse_"+group.after_path,metadataTools.apply(files[group.after_path],group.operations,group.before_shape,true)===files[group.before_path]);
 }
 const ids=parse("ACCEPTED_OBJECT_IDENTITIES_50.json"),oldIds=parse("reference/baseline217/ACCEPTED_OBJECT_IDENTITIES_49.json");
 const closure=parse("SOURCE_IMPORT_CLOSURE.json"),manifest=parse("CLOSED_ACCEPTED_OBJECT_MANIFEST.json");
 const inputs=parse("INPUT_BINDINGS.json"),activation=parse("ACTIVATION.TEMPLATE.json"),history=parse("PRESERVED_HISTORY.json");
 const targetsText=runner.slice(runner.indexOf("TARGETS = ")+10,runner.indexOf("STANDARD_PINS = ")).trim();
 check("python_TARGETS_has_no_unquoted_JSON_tokens",!/\b(?:null|true|false)\b/.test(targetsText.replace(/"(?:[^"\\]|\\.)*"/g,"")));
 const targets=JSON.parse(targetsText),target=targets[0];
 check("sole221_scope",targets.length===1&&target.module==="OneEightLow111FifteenSixReduction");
 check("dedicated_runner_packet221",runner.includes('PACKET = "research/checkpoints/fifteen-six-reduction-core-hosted221"'));
 check("dedicated_workflow_packet221",workflow.split("research/checkpoints/fifteen-six-reduction-core-hosted221").length-1===2&&!workflow.includes("hosted217"));
 check("dedicated_current_input_root",inputs.proposed_root==="research/checkpoints/fifteen-six-reduction-core-hosted221"&&inputs.proposed_workflow===".github/workflows/p196-fifteen-six-reduction-core-accepted.yml");
 check("source_scope_exact",same(inputs.source_scope.public_arities,[17,18])&&same(inputs.source_scope.full_literal_arities,[17,18])&&inputs.source_scope.wrapper26_selected===false);
 check("source_imports_only208",same(target.source_imports,["OneEightLow111ZeroNineFiniteRun"]));
 check("historical50",ids.objects.length===50&&new Set(ids.objects.map(r=>r.module)).size===50);
 check("old49_order_and_all_fields",same(ids.objects.slice(0,49),oldIds.objects));
 const selected=JSON.parse(runner.slice(runner.indexOf("SELECTED_PROVIDERS = ")+21,runner.indexOf("TARGETS = ")).trim());
 check("selected34",selected.length===34&&new Set(selected).size===34);
 check("selected_graph_order",same(selected,closure.topological_order));
 check("manifest_order",same(selected,manifest.objects.map(r=>r.module)));
 check("historical50_control_pin",runner.includes('PHYSICAL_CUSTODY = ('+fingerprint(files["ACCEPTED_OBJECT_IDENTITIES_50.json"]).bytes+', "'+fingerprint(files["ACCEPTED_OBJECT_IDENTITIES_50.json"]).sha256+'")'));
 const gates=[
  ['recorded50','require(len(recorded) == 50 and len({row["module"] for row in recorded}) == 50,'],
  ['selected34','require(len(SELECTED_PROVIDERS) == 34 and len(set(SELECTED_PROVIDERS)) == 34 and'],
  ['carriers34','require(len(carriers) == 34 and len({row["module"] for row in carriers}) == 34 and'],
  ['restored34','require(len(self.provider_paths) == 34, "Selected accepted providers did not all restore")'],
  ['finalized34','len(self.report["restored_accepted_objects"]) == 34)'],
  ['authority34','"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 34,']
 ];
 for(const [label,text] of gates)check("live_gate_"+label,runner.split(text).length-1===1);
 for(const text of ['len(self.provider_paths) == 47','len(self.report["restored_accepted_objects"]) == 47','"accepted_modules": 47,','len(recorded) == 49'])
  check("no_inherited_gate_"+text,!runner.includes(text));
 check("one_target_finalization",runner.includes("return len(admitted) == 1")&&!runner.includes("return len(admitted) == 2"));
 check("identity50_workflow_path",workflow.split("ACCEPTED_OBJECT_IDENTITIES_50.json").length-1===2&&!workflow.includes("ACCEPTED_OBJECT_IDENTITIES_49.json"));
 const oldManifest=parse("reference/baseline217/CLOSED_ACCEPTED_OBJECT_MANIFEST.json");
 const oldCarriers=Object.fromEntries(oldManifest.objects.map(r=>[r.module,r]));
 for(const row of manifest.objects){
  if(row.module!=="OneEightLow111ZeroNineFiniteRun")check("original_carrier_whole_"+row.module,same(row,oldCarriers[row.module]));
  check("selected_identity_join_"+row.module,ids.objects.some(r=>r.module===row.module&&r.binding_match===true&&r.symlink===false));
 }
 check("parts53",manifest.objects.reduce((n,r)=>n+r.parts.length,0)===53);
 check("object_bytes74896096",selected.reduce((n,m)=>n+ids.objects.find(r=>r.module===m).bytes,0)===74896096);
 check("unselected197_and207",!selected.includes("HeadTenTransientReflectedCarries")&&!selected.includes("OneEightLow111FifteenNineRepeatLower"));
 const graph=manifest.accepted_imports, visited=new Set(),active=new Set();
 function visit(m){if(m==="Std")return;if(active.has(m))throw Error("Cyclic graph "+m);if(visited.has(m))return;if(!graph[m])throw Error("Missing project graph "+m);active.add(m);for(const d of graph[m])visit(d);active.delete(m);visited.add(m);}
 for(const dep of target.source_imports)visit(dep);
 check("complete_minimal_reachable34",visited.size===34&&selected.every(m=>visited.has(m)));
 check("project_graph_exact_selected_keys",Object.keys(graph).length===34&&Object.keys(graph).every(m=>selected.includes(m)));
 check("target_not_provider",!selected.includes(target.module)&&!ids.objects.some(r=>r.module===target.module));
 check("208_imports_only_ancestor",same(graph.OneEightLow111ZeroNineFiniteRun,["ActualAncestorPhaseClosure"]));
 const source=files["source/"+target.module+".lean.txt"],audit=files["source/"+target.module+"Audit.lean.txt"];
 for(const [kind,text] of [["source",source],["audit",audit]]){
  const pin=fingerprint(text);
  check(kind+"_exact_target_pin",same(target[kind+"_pin"],[pin.bytes,pin.sha256])&&target[kind+"_git_sha1"]===pin.git_blob_sha1);
  const imports=text.split("\n").filter(s=>s.startsWith("import ")).map(s=>s.slice(7).trim());
  check(kind+"_actual_imports",same(imports,target[kind+"_imports"]));
  const commands=text.split("\n").filter(s=>/^#(?:check|print axioms) /.test(s));
  check(kind+"_whole_commands",same(commands,target[kind+"_commands"]));
  const namespace=text.split("\n").find(s=>s.startsWith("namespace ")).slice(10).trim();
  const queries=commands.map(s=>s.startsWith("#check ")?["check",namespace+"."+s.slice(7).trim()]:["axioms",namespace+"."+s.slice(14).trim()]);
  check(kind+"_qualified_order",same(queries,target[kind+"_queries"])&&queries.length===4);
 }
 check("two_full_literal_declarations",(audit.match(/^theorem literal_/gm)||[]).length===2&&target.literal_declarations===2);
 check("query_inventory_eight",target.source_queries.length+target.audit_queries.length===8);
 const b208=parse("accepted208/PROVIDER_CARRIER_DATA_BINDING.json"),t208=parse("accepted208/OBJECT_TRANSPORT.json");
 const r208=manifest.objects.find(r=>r.module==="OneEightLow111ZeroNineFiniteRun");
 check("208_original_decoded_identity",same(r208.expected_object,{module:r208.module,...b208.decoded_original}));
 check("208_four_original_parts",r208.parts.length===4&&r208.parts.every((p,i)=>Object.entries(t208.parts[i]).every(([k,v])=>same(p[k],v))));
 check("208_saved_threepass_join",b208.saved_native_gates.length===3&&b208.saved_native_gates.every(r=>r.status==="PASS"&&r.returncode===0));
 check("208_raw_receipt_identity",same(fingerprint(files["accepted208/LEAN_VERIFICATION.redacted.json"]),b208.receipt));
 check("208_admission_identity",same(fingerprint(files["accepted208/ROOT_COMPONENT_ADMISSION.json"]),b208.admission));
 check("208_no_repeat_or_live_restore",b208.current_native_runs===0&&b208.provider_replays===0&&b208.current_physical_restore===false);
 check("source_peer_whole_binding",fingerprint(files["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1===target.source_review_blob);
 for(const [label,path] of Object.entries(inputs.pin_paths)){
  check("input_whole_pin_"+label,same(inputs.pins[label],fingerprint(files[path])));
 }
 check("disabled_template",activation.enabled===false&&activation.activation_id===null&&activation.approved_preparation_commit===null&&activation.task===null&&activation.approved_task_id===null&&activation.current_control_review_pin===null);
 check("fresh_accounting_not_invented",activation.prior_accounting.prior_consumed_seconds===null&&activation.prior_accounting.all_column50_seconds===null&&activation.prior_accounting.all_column50_known_lower_bound_seconds===null);
 check("unknown70705_preserved",activation.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&activation.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
 check("actual_current_lower_bound",history.latest_observation.known_lower_bound_seconds==="5133.1741063019926");
 check("no_double_added208",history.actual208_reuse.charge_added_by_this_preparation===0);
 check("new218_219_220_once",["actual218_component_admission_Root_report","actual219_component_admission_Root_report","actual220_component_admission_Root_report"].every(k=>history.events.filter(e=>e.kind===k).length===1));
 check("all_old_events_retained",same(history.events.slice(0,JSON.parse(files["reference/baseline217/PRESERVED_HISTORY.json"]).events.length),JSON.parse(files["reference/baseline217/PRESERVED_HISTORY.json"]).events));
 check("old215_failure_preserved",history.events.some(e=>e.kind==="native215_reported_precompile_provider_count_failure_cost_pending")&&history.events.some(e=>e.kind==="actual215_precompile_restore_count_failure_cost_recovered_Root_report"));
 check("source_closure_correction_preserved",parse("SOURCE_CLOSURE_SCOPE_CORRECTION.json").extra197_selected===false);
 check("template_provider_authority34",activation.provider_restoration.accepted_modules===34&&activation.provider_restoration.provider_compile_count===0&&activation.provider_restoration.provider_replay_count===0);
 check("runner_and_workflow_pins",activation.approved_runner_sha256===fingerprint(runner).sha256&&activation.approved_workflow_sha256===fingerprint(workflow).sha256);
 check("manifest_activation_binding",same(activation.closed_manifest_pin,[fingerprint(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,fingerprint(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
 check("standard_full_body_exact",files["STANDARD_LIBRARY_PINS.json"]===files["reference/baseline217/STANDARD_LIBRARY_PINS.json"]);
 check("resources_exact_baseline",same(activation.limits,parse("reference/baseline217/ACTIVATION.TEMPLATE.json").limits)&&activation.runner_budget_seconds===750);
 check("no_ready_dedup",activation.deduplication.no_other_selected_target_launch_active===false&&activation.deduplication.no_observed_selected_target_acceptance===false&&activation.deduplication.selected_target_scope_checked===false);
 check("helper_definition_whole_retained",runner.includes(files["PUBLIC_EVIDENCE_EXPORT.py"])&&baselineRunner.includes(files["PUBLIC_EVIDENCE_EXPORT.py"]));
 const tailAnchor="    finally:\n        if run is not None:\n            emit_leaf_failure_excerpt";
 check("helper_postfinalize_call_retained",runner.indexOf(tailAnchor)>=0&&baselineRunner.indexOf(tailAnchor)>=0&&runner.slice(runner.indexOf(tailAnchor))===baselineRunner.slice(baselineRunner.indexOf(tailAnchor)));
 check("approved_failure_hook_whole_retained",runner.includes(files["reference/SHARED_LEAF_FAILURE_EXCERPT.py"])&&baselineRunner.includes(files["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]));
 check("artifact_always_and_pinned_upload",workflow.includes("if: always()")&&workflow.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 check("no_operative_activation_file",!Object.hasOwn(files,"ACTIVATION.json"));
 check("all_execution_counters_zero",Object.values(inputs.execution).every(v=>v===0));
 return {schema:"p196-sole221-current-author-data-observations-v1",status:observations.every(r=>r.pass)?"PASS":"FAIL",checks:observations.length,failed:observations.filter(r=>!r.pass),observations,native_runs:0,old_suites:0,source_proof_suite:0};
}