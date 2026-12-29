function verifySole235Controls(files,H){
 const rows=[],ok=(id,pass,detail)=>rows.push({id,pass:!!pass,detail});
 const J=p=>JSON.parse(files[p]),fp=p=>H.fingerprint(files[p]);
 const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
 const eq=(a,b)=>stable(a)===stable(b),map=J("BASELINE232_BODY_MAP.json"),base={};
 for(const[p,q]of Object.entries(map.map)){base[p]=files[q];ok("baseline_body_"+p,typeof files[q]==="string"&&eq(fp(q),map.original_body_pins[p]),q);}
 ok("baseline93_exact_count",Object.keys(base).length===93);
 const r=files["HOSTED_RUNNER.py"],w=files["HOSTED_WORKFLOW.yml.txt"],d=J("EXACT_CONTROLLER_DELTA.json");
 for(const[k,now,old,ops]of [["runner",r,base["HOSTED_RUNNER.py"],d.runner_groups],["workflow",w,base["HOSTED_WORKFLOW.yml.txt"],d.workflow_groups]]){
  ok(k+"_baseline_pin",eq(H.fingerprint(old),d["baseline_"+k]));ok(k+"_current_pin",eq(H.fingerprint(now),d["current_"+k]));
  let text=old;
  for(const[i,x]of ops.entries()){ok(k+"_forward_occurrences_"+i,text.split(x.before).length-1===x.occurrences,x.id);text=text.split(x.before).join(x.after);}
  ok(k+"_whole_forward",text===now);
  for(const[i,x]of [...ops].reverse().entries()){ok(k+"_inverse_occurrences_"+i,text.split(x.after).length-1===x.occurrences,x.id);text=text.split(x.after).join(x.before);}
  ok(k+"_whole_inverse",text===old);
 }
 ok("six_runner_four_workflow_groups",d.runner_groups.length===6&&d.workflow_groups.length===4);
 function span(s,a,b){const i=s.indexOf(a),j=s.indexOf(b,i+a.length);return i>=0&&j>i?s.slice(i,j):null;}
 for(const[id,a,b]of [
 ["constants_runtime_resources","STANDARD_PINS = ","class VerificationError"],
 ["hash_download_functions","class VerificationError","def validate_closed_manifest"],
 ["provider_closure_validator","def validate_closed_manifest","def parse_queries"],
 ["complete_query_parser","def parse_queries","class Run:"],
 ["save_lease_download","    def save(self):","    def native_environment("],
 ["native_environment_stage_cleanup","    def native_environment(","    def restore_providers("],
 ["provider_restoration","    def restore_providers(","    def execute("],
 ["native_three_stage_engine","    def execute(","    def finalize("],
 ["failure_excerpt","def emit_leaf_failure_excerpt","def emit_public_admitted_evidence"],
 ["public_evidence_helper","def emit_public_admitted_evidence","def main("]
 ]){const s=span(base["HOSTED_RUNNER.py"],a,b);ok("unchanged_"+id,s!==null&&span(r,a,b)===s);}
 ok("main_function_unchanged",r.slice(r.indexOf("def main("))===base["HOSTED_RUNNER.py"].slice(base["HOSTED_RUNNER.py"].indexOf("def main(")));
 ok("finalization_only_status_label",span(r,"    def finalize(","def validate_activation(").replace("PASS_THIRTEEN_EIGHT_SUCCESSOR_CORE","PASS_SMALL_SEVEN_LOWER_FOUR_CORE")===span(base["HOSTED_RUNNER.py"],"    def finalize(","def validate_activation("));
 ok("activation_only_scope_label",span(r,"def validate_activation(","def emit_leaf_failure_excerpt").replace("ROOT_APPROVED_THIRTEEN_EIGHT_SUCCESSOR_CORE_ACCEPTED_OBJECTS_ONLY","ROOT_APPROVED_SMALL_SEVEN_LOWER_FOUR_CORE_ACCEPTED_OBJECTS_ONLY")===span(base["HOSTED_RUNNER.py"],"def validate_activation(","def emit_leaf_failure_excerpt"));
 ok("bootstrap_retry_body_unchanged",span(w,"          def fetch(","          save()\n          try:")===span(base["HOSTED_WORKFLOW.yml.txt"],"          def fetch(","          save()\n          try:"));
 const inp=J("INPUT_BINDINGS.json"),t=J("ACTIVATION.TEMPLATE.json"),targets=JSON.parse(r.match(/^TARGETS = (.+)$/m)[1]),target=targets[0];
 ok("one235_target",targets.length===1&&target.module==="OneEightLow111ThirteenEightSuccessor");
 ok("current_target_all_metadata_exact",eq(targets,inp.ordered_targets));
 ok("python_target_literal_has_no_json_special_values",!/: ?(?:null|true|false)(?:,|})/.test(JSON.stringify(targets)));
 const source="source/OneEightLow111ThirteenEightSuccessor.lean.txt",audit="source/OneEightLow111ThirteenEightSuccessorAudit.lean.txt";
 ok("corrected235_source9ed_exact",fp(source).git_blob_sha1==="9ed7758d16372193e1433040883fc7d42baf5430"&&eq([fp(source).bytes,fp(source).sha256],target.source_pin));
 ok("full235_audit_a2b7_exact",fp(audit).git_blob_sha1==="a2b7b0391832f10986af4bba4b9e3480640ead01"&&eq([fp(audit).bytes,fp(audit).sha256],target.audit_pin));
 ok("source_and_audit_exact_to_corrected_carrier",files[source]===files["reference/source235/source/OneEightLow111ThirteenEightSuccessor.lean"]&&files[audit]===files["reference/source235/source/OneEightLow111ThirteenEightSuccessorAudit.lean"]);
 const cmds=s=>s.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
 ok("source_complete_four_commands",target.source_commands.length===4&&eq(cmds(files[source]),target.source_commands));
 ok("audit_complete_four_commands",target.audit_commands.length===4&&eq(cmds(files[audit]),target.audit_commands));
 ok("two_full_literals",target.literal_declarations===2&&(files[audit].match(/^theorem literal_/gm)||[]).length===2);
 const queryFor=(s,ns)=>cmds(s).map(x=>x.startsWith("#check ")?["check",ns+"."+x.slice(7)]:["axioms",ns+"."+x.slice(14)]);
 ok("source_qualified_query_inventory",eq(queryFor(files[source],"P196.Research.OneEightLow111ThirteenEightSuccessor"),target.source_queries));
 ok("audit_qualified_query_inventory",eq(queryFor(files[audit],"P196.Research.OneEightLow111ThirteenEightSuccessorAudit"),target.audit_queries));
 const q=J("QUERY_INVENTORY.json");ok("total_eight_output_schema_retained",q.ordered_outputs===8&&q.ordered_outputs===JSON.parse(base["QUERY_INVENTORY.json"]).ordered_outputs);
 for(const k of ["source_commands","source_queries","audit_commands","audit_queries","source_imports","audit_imports","literal_declarations"])ok("inventory_join_"+k,eq(q[k],target[k]));
 ok("sole_actual228_import",eq(target.source_imports,["OneEightLow111SmallSurvivorSuccessor"])&&files[source].startsWith("import OneEightLow111SmallSurvivorSuccessor\n"));
 ok("audit_import_target",eq(target.audit_imports,[target.module])&&files[audit].startsWith("import "+target.module+"\n"));
 const auth=J("CURRENT_SOURCE_AUTHORITY.json"),peer=J("reference/peer235/PEER_COMPLETE.json");
 ok("source_genuine206_18",auth.current_source_comparisons===206&&auth.proof_interface_assessments===18&&peer.current_unique_comparisons===206&&peer.proof_interface_assessments===18);
 ok("genuine_source_peer_identity",fp("reference/peer235/INDEPENDENT_SOURCE_REVIEW.json").git_blob_sha1==="8ae38bf9949dd6775a986a3ad7befec470fe5c18"&&target.source_review_blob===auth.genuine_peer.git_blob_sha1);
 ok("source_peer_corrected_source_audit",eq(peer.source,fp(source))&&eq(peer.full_literal_audit,fp(audit)));
 ok("full17_17_source_authority",eq(peer.full_interfaces,[17,17])&&eq(peer.full_literal_interfaces,[17,17])&&eq(inp.source_scope.public_arities,[17,17])&&eq(inp.source_scope.full_literal_arities,[17,17]));
 ok("wrong_row_original_and_delta_retained",typeof files["reference/source235/history/initial_packet/source/OneEightLow111ThirteenEightSuccessor.lean"]==="string"&&fp("reference/source235/ONE_LINE_CORRECTION.json").git_blob_sha1==="08d7e2b1c333a2f2c0d3a5e4c3ab220bf4d669cf"&&auth.wrong_row_original_retained===true);
 ok("no_source_suite_credit_or_execution",auth.source_suite_rerun===0&&inp.reused_source_peer.source_proof_suite_repeated===0&&auth.native235===false);

 for(const[k,p]of Object.entries(inp.pin_paths))ok("whole_pin_join_"+k,typeof files[p]==="string"&&eq(fp(p),inp.pins[k]),p);
 const actual=J("BASELINE_ACTUAL_CONTROL_BINDINGS.json");
 ok("actual232_head_run",actual.actual_head==="0559cc8a046c3492c141a94ec321f6372827bae3"&&actual.run_id===52542121823&&actual.job_id===162562340813);
 ok("admitted232_authority",fp("reference/actual232/ROOT_COMPONENT_ADMISSION.json").git_blob_sha1==="31a8832043f06475263ce94bc84a110d925b35c6"&&actual.admission_publication==="7b02775a252d652ea7323060e55f426aac107304");
 ok("actual232_genuine205_12",fp("reference/actual232/ROOT_CURRENT_CONTROL_REVIEW.json").git_blob_sha1==="cf11f7c22fb4854bb3bdf08ff81d85c2775a1c01"&&actual.genuine_control_comparisons===205&&actual.genuine_control_assessments===12);
 ok("actual232_opaque_receipt",fp("reference/actual232/LEAN_VERIFICATION.redacted.json").git_blob_sha1==="6eb051fe76b8fc3787eeb36386f197d7011317f3"&&fp("reference/actual232/LEAN_VERIFICATION.redacted.json").bytes===291318&&actual.raw_native_receipt_JSON_parse_or_reserialization===false);
 ok("old_activation_not_reused",fp("reference/actual232/ORIGINAL_ACTIVATION.json").git_blob_sha1==="fe175fd5311f6baf1d1bddee53d2dcf7df7a04a0"&&actual.activation_reused===false);
 const ids=J("ACCEPTED_OBJECT_IDENTITIES_52.json"),closed=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),oldClosed=JSON.parse(base["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),graph=J("SOURCE_IMPORT_CLOSURE.json"),oldGraph=JSON.parse(base["SOURCE_IMPORT_CLOSURE.json"]);
 ok("identity52_exact",files["ACCEPTED_OBJECT_IDENTITIES_52.json"]===base["ACCEPTED_OBJECT_IDENTITIES_52.json"]&&ids.objects.length===52);
 ok("provider36_count",closed.objects.length===36);
 for(const[i,row]of closed.objects.entries())ok("provider_row_unchanged_"+i,eq(row,oldClosed.objects[i]),row.module);
 ok("parts72",closed.objects.reduce((n,x)=>n+x.parts.length,0)===72);
 ok("raw81937768",closed.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===81937768);
 ok("six_count_joins",eq(inp.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
 ok("provider_graph_unchanged",eq(graph.accepted_imports,oldGraph.accepted_imports)&&eq(graph.topological_order,oldGraph.topological_order));
 ok("only_direct228",eq(graph.direct_imports,["OneEightLow111SmallSurvivorSuccessor"])&&eq(inp.provider_selection.selected_direct_target_imports,graph.direct_imports));
 const selected=JSON.parse(r.match(/^SELECTED_PROVIDERS = (.+)$/m)[1]),seen=new Set();
 function visit(m){if(m==="Std"||seen.has(m))return;seen.add(m);for(const n of graph.accepted_imports[m]||[])visit(n);}
 for(const m of graph.direct_imports)visit(m);
 ok("minimal_complete36_graph",seen.size===36&&selected.length===36&&selected.every(x=>seen.has(x))&&closed.objects.every(x=>seen.has(x.module)));
 ok("232_234_235_not_provider",!selected.includes("OneEightLow111SmallSevenLowerFour")&&!selected.includes("OneEightLow111FiveThirteenNineSuccessor")&&!selected.includes(target.module));
 const restored=JSON.parse(JSON.stringify(closed));restored.target_order=oldClosed.target_order;restored.provenance.graph=oldClosed.provenance.graph;restored.qualification=oldClosed.qualification;
 ok("closed_only_three_metadata_fields",eq(restored,oldClosed));
 ok("closed_graph_pin",eq(closed.provenance.graph,fp("SOURCE_IMPORT_CLOSURE.json")));
 ok("target_order_joins",eq(closed.target_order,[target.module])&&eq(t.target_order,[target.module])&&t.maximum_new_targets===1);

 ok("runtime1471_exact",files["STANDARD_LIBRARY_PINS.json"]===base["STANDARD_LIBRARY_PINS.json"]&&J("STANDARD_LIBRARY_PINS.json").files.length===1471&&eq(inp.runtime,JSON.parse(base["INPUT_BINDINGS.json"]).runtime));
 ok("public_helper_exact",files["PUBLIC_EVIDENCE_EXPORT.py"]===base["PUBLIC_EVIDENCE_EXPORT.py"]);
 ok("resources_exact",eq(inp.resources,JSON.parse(base["INPUT_BINDINGS.json"]).resources)&&eq(t.limits,JSON.parse(base["ACTIVATION.TEMPLATE.json"]).limits));
 ok("cpu600_wall600",r.includes('"cpu_seconds": 600')&&r.includes('"wall_seconds": 600')&&r.includes("resource.setrlimit(resource.RLIMIT_CPU, (600, 600))"));
 ok("wrapper750_reserve30",r.includes("RUNNER_BUDGET_NS = 750 * 10**9")&&r.includes("FINAL_RESERVE_NS = 30 * 10**9"));
 ok("outer14_13",w.includes("timeout-minutes: 14")&&w.includes("timeout-minutes: 13"));
 ok("three_leaf_stages",(span(r,"    def execute(","    def finalize(").match(/"leaf",/g)||[]).length===3);
 ok("same_object_checks",(r.match(/require\(fingerprint\(target\) == pin,/g)||[]).length===2);
 ok("exact797_owner_guard",r.includes('task["owner"] == "bowen" and task["agentNumber"] == 797'));
 ok("disabled_fresh_null",t.enabled===false&&t.task===null&&t.approved_task_id===null&&t.activation_id===null&&t.approved_preparation_commit===null&&t.current_control_review_pin===null);
 ok("input_authority_null",Object.values(inp.authority).every(x=>x===null));
 ok("operative_costs_null",t.prior_accounting.prior_consumed_seconds===null&&t.prior_accounting.all_column50_seconds===null&&t.prior_accounting.all_column50_known_lower_bound_seconds===null);
 ok("source_peer_not_control_self_approval",auth.controls_independently_approved===false&&auth.source_peer_is_not_current_control_approval===true);
 ok("fresh235_scope",inp.proposed_root==="research/checkpoints/thirteen-eight-successor-core-hosted235"&&inp.proposed_workflow===".github/workflows/p196-thirteen-eight-successor-core.yml"&&r.includes(inp.proposed_root)&&w.includes(inp.proposed_root)&&w.includes(inp.proposed_workflow));
 ok("runner_workflow_hash_joins",w.split(fp("HOSTED_RUNNER.py").sha256).length-1===2&&t.approved_runner_sha256===fp("HOSTED_RUNNER.py").sha256&&t.approved_workflow_sha256===fp("HOSTED_WORKFLOW.yml.txt").sha256);
 ok("scope_status_schema",r.includes("PASS_THIRTEEN_EIGHT_SUCCESSOR_CORE")&&r.includes("p196-thirteen-eight-successor-native235-result-v1")&&r.includes("ROOT_APPROVED_THIRTEEN_EIGHT_SUCCESSOR_CORE_ACCEPTED_OBJECTS_ONLY"));
 const a=J("CURRENT_PREPARATION_ACCOUNTING.json");
 ok("known6733_exactnull_unknown70705",a.known_lower_bound_seconds==="6733.5973949069926"&&a.exact_total_seconds===null&&a.old70705==="INTERRUPTED_UNKNOWN"&&a.unknown_remainder==="UNQUANTIFIED");
 const dec=s=>{const[x,y=""]=s.split(".");return BigInt(x)*10n**13n+BigInt(y.padEnd(13,"0"));};
 ok("closed231_once",a.closed_original231.whole_seconds==="625.078345715"&&a.closed_original231.Root_reported_counted_once===true&&dec(a.earlier235_assignment_observation)+dec(a.closed_original231.whole_seconds)===dec(a.known_lower_bound_seconds));
 ok("232_not_added_again",a.actual232.whole_seconds==="39.075948888"&&a.actual232.added_again===false);
 const p234=a.pending_at_assembly.find(x=>x.scope==="234"),p233=a.pending_at_assembly.find(x=>x.scope==="original233"),dg=a.pending_at_assembly.find(x=>x.scope==="231diag1");
 ok("234_failed_unadmitted",p234.status==="ROOT_REPORTED_FAILED_SOURCE_COMPILE_ZERO_ADMISSION"&&p234.admission===null&&p234.selected_as235_provider===false&&p234.whole_cost===null);
 ok("233_whole_unknown",p233.whole_cost===null&&p233.leaf_is_not_whole===true&&p233.leaf_added===false);
 ok("diag_failure_no_source_inference",dg.status==="ROOT_REPORTED_PROVIDER_RESTORATION_HTTP429_BEFORE_ANY_LEAF"&&dg.source_failure_inferred===false&&dg.whole_cost===null);

 const md=J("EXACT_METADATA_DELTA.json");
 function apply(v,ops,reverse){let x=JSON.parse(JSON.stringify(v));for(const z of reverse?[...ops].reverse():ops){let p=x;for(const k of z.path.slice(0,-1))p=p[k];const has=reverse?z.before_present:z.after_present,value=reverse?z.before:z.after,key=z.path.at(-1);if(!z.path.length)x=value;else if(has)p[key]=JSON.parse(JSON.stringify(value));else delete p[key];}return x;}
 for(const m of md.documents){ok("metadata_old_pin_"+m.path,eq(fp(m.baseline_path),m.baseline));ok("metadata_current_pin_"+m.path,eq(fp(m.path),m.current));ok("metadata_forward_"+m.path,eq(apply(J(m.baseline_path),m.operations,false),J(m.path)));ok("metadata_inverse_"+m.path,eq(apply(J(m.path),m.operations,true),J(m.baseline_path)));}
 ok("metadata9_357",md.documents.length===9&&md.operation_count===357&&md.documents.reduce((n,x)=>n+x.operations.length,0)===357);
 ok("prefreeze_findings_retained",typeof files["history/INITIAL_TEXT_BUILDER.js"]==="string"&&J("history/TEXT_BUILDER_INVERSE_ORDER_CORRECTION.json").native_or_controller_executed===false&&J("history/QUERY_COUNT_SCHEMA_CORRECTION.json").checker_execution_before_correction===false);
 ok("execution_zero",Object.values(inp.execution).every(x=>x===0));
 return{schema:"p196-sole235-author-current-control-comparisons-v1",status:rows.every(x=>x.pass)?"PASS_AUTHOR_DATA_ONLY":"FAILED_AUTHOR_COMPARISON",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),records:rows,current_source_suite_execution:0,prior_control_suite_execution:0,native_controller_helper_execution:0};
}
