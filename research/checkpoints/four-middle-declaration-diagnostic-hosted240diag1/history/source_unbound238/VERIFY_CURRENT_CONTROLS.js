function verifySole238Controls(files,H){
 const rows=[],ok=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const J=p=>JSON.parse(files[p]),fp=p=>H.fingerprint(files[p]),bp=p=>"reference/baseline235/"+p;
 const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
 const eq=(a,b)=>stable(a)===stable(b),r=files["HOSTED_RUNNER.py"],w=files["HOSTED_WORKFLOW.yml.txt"],br=files[bp("HOSTED_RUNNER.py")],bw=files[bp("HOSTED_WORKFLOW.yml.txt")],d=J("EXACT_CONTROLLER_DELTA.json");
 for(const[k,now,old,ops]of [["runner",r,br,d.runner_groups],["workflow",w,bw,d.workflow_groups]]){
  ok(k+"_baseline_pin",eq(H.fingerprint(old),d["baseline_"+k]));ok(k+"_current_pin",eq(H.fingerprint(now),d["current_"+k]));
  let text=old;for(const[i,x]of ops.entries()){ok(k+"_forward_occurrences_"+i,text.split(x.before).length-1===x.occurrences,x.id);text=text.split(x.before).join(x.after);}ok(k+"_whole_forward",text===now);
  for(const[i,x]of [...ops].reverse().entries()){ok(k+"_inverse_occurrences_"+i,text.split(x.after).length-1===x.occurrences,x.id);text=text.split(x.after).join(x.before);}ok(k+"_whole_inverse",text===old);
 }
 ok("seven_runner_four_workflow_groups",d.runner_groups.length===7&&d.workflow_groups.length===4);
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
 ]){const s=span(br,a,b);ok("unchanged_"+id,s!==null&&span(r,a,b)===s);}
 ok("main_function_unchanged",r.slice(r.indexOf("def main("))===br.slice(br.indexOf("def main(")));
 ok("finalization_only_status_label",span(r,"    def finalize(","def validate_activation(").replace("PASS_TWELVE_MIDDLE_SUCCESSOR_CORE","PASS_THIRTEEN_EIGHT_SUCCESSOR_CORE")===span(br,"    def finalize(","def validate_activation("));
 ok("activation_only_scope_label",span(r,"def validate_activation(","def emit_leaf_failure_excerpt").replace("ROOT_APPROVED_TWELVE_MIDDLE_SUCCESSOR_CORE_ACCEPTED_OBJECTS_ONLY","ROOT_APPROVED_THIRTEEN_EIGHT_SUCCESSOR_CORE_ACCEPTED_OBJECTS_ONLY").replace("    require(False, \"SOURCE238_GENUINE_SOURCE_REVIEW_UNBOUND: exact independent receipt and reviewed binding successor required before activation\")\n","")===span(br,"def validate_activation(","def emit_leaf_failure_excerpt"));
 ok("bootstrap_retry_body_unchanged",span(w,"          def fetch(","          save()\n          try:")===span(bw,"          def fetch(","          save()\n          try:"));
 const inp=J("INPUT_BINDINGS.json"),t=J("ACTIVATION.TEMPLATE.json"),targets=JSON.parse(r.match(/^TARGETS = (.+)$/m)[1]),target=targets[0],module="OneEightLow111TwelveMiddleSuccessor";
 ok("sole238_target",targets.length===1&&target.module===module);
 ok("current_target_all_metadata_exact",eq(targets,inp.ordered_targets));
 ok("python_target_literal_no_json_special_values",!/: ?(?:null|true|false)(?:,|})/.test(JSON.stringify(targets)));
 const source="source/"+module+".lean.txt",audit="source/"+module+"Audit.lean.txt";
 ok("sourcee6be_exact",fp(source).git_blob_sha1==="e6be8d7f5f88fa546dcbdecdf31cfe88a51a8a4d"&&eq([fp(source).bytes,fp(source).sha256],target.source_pin));
 ok("auditf433_exact",fp(audit).git_blob_sha1==="f4330bd39de8c0438734f7f7e5ebaada1c809dab"&&eq([fp(audit).bytes,fp(audit).sha256],target.audit_pin));
 ok("whole_source_and_audit_unchanged",files[source]===files["reference/source238/draft/"+module+".lean"]&&files[audit]===files["reference/source238/draft/"+module+"Audit.lean"]);
 const q=J("QUERY_INVENTORY.json"),auth=J("CURRENT_SOURCE_AUTHORITY.json");
 function inventory(raw){const ns=raw.match(/^namespace (\S+)$/m)[1],commands=raw.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));return{commands,queries:commands.map(x=>x.startsWith("#check ")?["check",ns+"."+x.slice(7)]:["axioms",ns+"."+x.slice(14)]),imports:[...raw.matchAll(/^import (\S+)$/gm)].map(x=>x[1])};}
 for(const[k,p]of [["source",source],["audit",audit]]){const x=inventory(files[p]);ok(k+"_four_exact_commands",x.commands.length===4&&eq(x.commands,target[k+"_commands"])&&eq(x.commands,q[k+"_commands"]));ok(k+"_four_exact_queries",eq(x.queries,target[k+"_queries"])&&eq(x.queries,q[k+"_queries"]));ok(k+"_imports",eq(x.imports,target[k+"_imports"])&&eq(x.imports,q[k+"_imports"]));ok(k+"_query_pairs",x.queries[0][0]==="check"&&x.queries[1][0]==="axioms"&&x.queries[0][1]===x.queries[1][1]&&x.queries[2][0]==="check"&&x.queries[3][0]==="axioms"&&x.queries[2][1]===x.queries[3][1]);}
 ok("full_two_literal_declarations",([...files[audit].matchAll(/^theorem literal_/gm)].length)===2&&target.literal_declarations===2);
 ok("full18_17_authority_and_scope",eq(q.public_arities,[18,17])&&eq(q.full_literal_arities,[18,17])&&eq(inp.source_scope.public_arities,[18,17])&&eq(inp.source_scope.full_literal_arities,[18,17]));
 ok("audit_description19772",q.full_literal_gate==="Complete unchanged19772-byte audit: four ordered outputs, both full18/17 literal contracts"&&fp(audit).bytes===19772);
 ok("four_plus_four_outputs",q.ordered_outputs===8&&inp.source_scope.source_outputs===4&&inp.source_scope.audit_outputs===4&&t.maximum_new_targets===1);
 ok("genuine_source_authority_unresolved",auth.status==="REQUIRED_UNRESOLVED_GENUINE_INDEPENDENT_SOURCE_REVIEW"&&auth.genuine_peer===null&&auth.peer_descriptor===null&&auth.peer_readback===null&&auth.independent_source_reviewer===null);
 ok("source_and_control_authorship_disclosed",auth.source_author==="/root/cap_continuation"&&auth.current_control_author==="/root/cap_continuation"&&auth.author_evidence_is_independent_approval===false);
 ok("source_authority_not_fabricated",["source_review_blob","source_peer_descriptor","source_peer_readback","source_peer_carrier"].every(k=>target[k]==="")&&inp.reused_source_peer.main===null&&inp.reused_source_peer.comparisons===null);
 ok("explicit_fail_closed_guard_first",r.includes("def validate_activation(activation, script_path):\n"+"    require(False, \"SOURCE238_GENUINE_SOURCE_REVIEW_UNBOUND: exact independent receipt and reviewed binding successor required before activation\")\n")&&r.split("    require(False, \"SOURCE238_GENUINE_SOURCE_REVIEW_UNBOUND: exact independent receipt and reviewed binding successor required before activation\")\n").length-1===1);
 ok("native_source_pending",auth.no_native_authority===true&&auth.source_suite_repeated===0&&inp.reused_source_peer.source_proof_suite_repeated===0);
 ok("source_prefreeze_history_preserved",typeof files["reference/source238/history/PREFREEZE_SOURCE_OBSERVATION.json"]==="string");
 for(const[k,p]of Object.entries(inp.pin_paths))ok("whole_pin_join_"+k,p===null?(["source_peer","source_peer_descriptor","source_peer_readback","source_peer_member_index"].includes(k)&&inp.pins[k]===null):(typeof files[p]==="string"&&eq(fp(p),inp.pins[k])),p);
 ok("pin_keys_exact",eq(Object.keys(inp.pins).sort(),Object.keys(inp.pin_paths).sort()));
 const actual=J("BASELINE_ACTUAL_CONTROL_BINDINGS.json"),admission=J("reference/actual235/ROOT_COMPONENT_ADMISSION.json"),cost=J("reference/actual235/UNIQUE_COST_EVENT.json");
 ok("actual235_run_head",actual.actual_head==="62a85e0241d814198cb42d90949f9886d3ae51ec"&&actual.run_id===52558843647&&actual.job_id===162620367195);
 ok("actual235_admitted",fp("reference/actual235/ROOT_COMPONENT_ADMISSION.json").git_blob_sha1==="58ca10e1a40f8c3721496f623fb9012111175605"&&admission.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&admission.module==="OneEightLow111ThirteenEightSuccessor");
 ok("actual235_genuine378_14",fp("reference/actual235/ROOT_CURRENT_CONTROL_REVIEW.json").git_blob_sha1==="b1fb269400aaa373b55052094356b1da3b659739"&&actual.genuine_control_comparisons===378&&actual.genuine_control_assessments===14);
 ok("actual235_opaque_receipt",fp("reference/actual235/LEAN_VERIFICATION.redacted.json").git_blob_sha1==="6fa88a443a90cf80a6ec2622e70ae33e0b1ccb66"&&fp("reference/actual235/LEAN_VERIFICATION.redacted.json").bytes===299286&&actual.raw_native_receipt_JSON_parse_or_reserialization===false);
 ok("actual235_consumed_activation_retained",fp("reference/actual235/ORIGINAL_ACTIVATION.json").git_blob_sha1==="9ce59298628ac9eab875587ca91ab7d2cad3dc0e"&&actual.activation_reused===false);
 ok("baseline_runner_actual_pin",H.fingerprint(br).git_blob_sha1==="558e86cbf21ee1c1a36b1ecad80be4cdc53cc0cf");
 ok("baseline_workflow_actual_pin",H.fingerprint(bw).git_blob_sha1==="b3e8e90163387cfe1aadbe1fdba3ec58ff1e1a6b");
 ok("baseline_metadata_correction_retained",fp(bp("QUERY_INVENTORY.json")).git_blob_sha1==="d3b657758d6babe6227a7be73c896a5ce9cbe46f"&&fp(bp("METADATA_CORRECTION_DELTA.json")).git_blob_sha1==="d5011a52d22e757ab9190f50cf59d8557299b85a");
 const ids=J("ACCEPTED_OBJECT_IDENTITIES_52.json"),closed=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),oldClosed=J(bp("CLOSED_ACCEPTED_OBJECT_MANIFEST.json")),graph=J("SOURCE_IMPORT_CLOSURE.json"),oldGraph=J(bp("SOURCE_IMPORT_CLOSURE.json"));
 ok("identity52_exact",files["ACCEPTED_OBJECT_IDENTITIES_52.json"]===files[bp("ACCEPTED_OBJECT_IDENTITIES_52.json")]&&ids.objects.length===52);
 ok("provider36_count",closed.objects.length===36);
 for(const[i,row]of closed.objects.entries())ok("provider_row_exact_"+i,eq(row,oldClosed.objects[i]),row.module);
 ok("parts72",closed.objects.reduce((n,x)=>n+x.parts.length,0)===72);
 ok("raw81937768",closed.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===81937768);
 ok("six_count_joins",eq(inp.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
 ok("provider_graph_all_rows_unchanged",eq(graph.accepted_imports,oldGraph.accepted_imports)&&eq(graph.topological_order,oldGraph.topological_order));
 ok("direct228_only",eq(graph.direct_imports,["OneEightLow111SmallSurvivorSuccessor"])&&eq(inp.provider_selection.selected_direct_target_imports,graph.direct_imports));
 const selected=JSON.parse(r.match(/^SELECTED_PROVIDERS = (.+)$/m)[1]),seen=new Set(),positions=new Map(graph.topological_order.map((v,i)=>[v,i]));
 function visit(m){if(m==="Std"||seen.has(m))return;if(!Object.hasOwn(graph.accepted_imports,m))throw Error("missing provider import "+m);seen.add(m);for(const n of graph.accepted_imports[m])visit(n);}
 for(const m of graph.direct_imports)visit(m);
 ok("minimal_complete36",seen.size===36&&selected.length===36&&selected.every(x=>seen.has(x))&&closed.objects.every(x=>seen.has(x.module)));
 ok("topological_order_valid",Object.entries(graph.accepted_imports).every(([m,ds])=>ds.every(n=>n==="Std"||positions.get(n)<positions.get(m))));
 ok("235_not_selected_provider_or_target",!selected.includes("OneEightLow111ThirteenEightSuccessor")&&!targets.some(x=>x.module==="OneEightLow111ThirteenEightSuccessor"));
 ok("no_extra_wrapper_or_unaccepted_provider",!selected.includes(target.module)&&inp.source_scope.wrapper26_selected===false&&inp.source_scope.additional_target_selected===false&&eq(inp.provider_selection.unresolved,[]));
 const restore=JSON.parse(JSON.stringify(closed));restore.target_order=oldClosed.target_order;restore.provenance.graph=oldClosed.provenance.graph;restore.qualification=oldClosed.qualification;
 ok("closed_only_three_metadata_changes",eq(restore,oldClosed));
 ok("closed_graph_hash",eq(closed.provenance.graph,fp("SOURCE_IMPORT_CLOSURE.json")));
 ok("all_target_orders_match",eq(closed.target_order,[module])&&eq(t.target_order,[module])&&eq(inp.ordered_targets,targets));
 ok("std1471_exact",files["STANDARD_LIBRARY_PINS.json"]===files[bp("STANDARD_LIBRARY_PINS.json")]&&J("STANDARD_LIBRARY_PINS.json").files.length===1471&&eq(inp.runtime,J(bp("INPUT_BINDINGS.json")).runtime));
 ok("helper_exact",files["PUBLIC_EVIDENCE_EXPORT.py"]===files[bp("PUBLIC_EVIDENCE_EXPORT.py")]);
 ok("source_and_provider_source_not_executed",inp.execution.source_proof_suite===0&&inp.execution.provider_compile===0&&inp.execution.provider_replay===0&&inp.execution.physical_provider_restore===0);
 ok("resources_exact",eq(inp.resources,J(bp("INPUT_BINDINGS.json")).resources)&&eq(t.limits,J(bp("ACTIVATION.TEMPLATE.json")).limits));
 ok("cpu600_wall600_memory_stack_cpu1",t.limits.cpu_seconds===600&&t.limits.wall_seconds===600&&t.limits.memory_bytes===8589934592&&t.limits.stack_bytes===67108864&&t.limits.cpu_count===1&&r.includes("resource.setrlimit(resource.RLIMIT_CPU, (600, 600))"));
 ok("wrapper750_reserve30",r.includes("RUNNER_BUDGET_NS = 750 * 10**9")&&r.includes("FINAL_RESERVE_NS = 30 * 10**9"));
 ok("outer14_13",w.includes("timeout-minutes: 14")&&w.includes("timeout-minutes: 13"));
 ok("three_stages_only",(span(r,"    def execute(","    def finalize(").match(/"leaf",/g)||[]).length===3);
 ok("same_object_checks",(r.match(/require\(fingerprint\(target\) == pin,/g)||[]).length===2);
 ok("exact_actor797_owner",r.includes('task["owner"] == "bowen" and task["agentNumber"] == 797')&&eq(inp.required_actual_actor,{owner:"bowen",agentNumber:797,task:null,fence:null,expiresAt:null}));
 ok("disabled_template_fields",t.enabled===false&&t.task===null&&t.approved_task_id===null&&t.activation_id===null&&t.approved_preparation_commit===null&&t.current_control_review_pin===null);
 ok("input_authority_null",Object.entries(inp.authority).every(([k,x])=>k==="explicit_source_review_blocker"?x===true:x===null));
 ok("operative_cost_fields_null",t.prior_accounting.prior_consumed_seconds===null&&t.prior_accounting.all_column50_seconds===null&&t.prior_accounting.all_column50_known_lower_bound_seconds===null);
 ok("current_review_required",J("CURRENT_CONTROL_REVIEW.REQUIRED.json").current_independent_control_peer===null&&J("CURRENT_CONTROL_REVIEW.REQUIRED.json").no_native_authority===true);
 ok("fresh238_paths",inp.proposed_root==="research/checkpoints/twelve-middle-successor-core-hosted238"&&inp.proposed_workflow===".github/workflows/p196-twelve-middle-successor-core.yml"&&r.includes(inp.proposed_root)&&w.includes(inp.proposed_root)&&w.includes(inp.proposed_workflow));
 ok("runner_workflow_pin_joins",w.split(fp("HOSTED_RUNNER.py").sha256).length-1===2&&t.approved_runner_sha256===fp("HOSTED_RUNNER.py").sha256&&t.approved_workflow_sha256===fp("HOSTED_WORKFLOW.yml.txt").sha256);
 ok("scope_status_schema",r.includes("PASS_TWELVE_MIDDLE_SUCCESSOR_CORE")&&r.includes("p196-twelve-middle-successor-native238-result-v1")&&r.includes("ROOT_APPROVED_TWELVE_MIDDLE_SUCCESSOR_CORE_ACCEPTED_OBJECTS_ONLY"));
 const a=J("CURRENT_PREPARATION_ACCOUNTING.json"),dec=s=>{const[x,y=""]=s.split(".");return BigInt(x)*10n**13n+BigInt(y.padEnd(13,"0"));};
 ok("known7607_exactnull_unknown70705",a.known_lower_bound_seconds==="7607.8796927499926"&&a.exact_total_seconds===null&&a.old70705==="INTERRUPTED_UNKNOWN"&&a.unknown_remainder==="UNQUANTIFIED");
 ok("235_unique_cost_once",cost.actual_whole_wrapper_seconds==="39.672158636"&&dec(cost.prior_known_lower_bound_seconds)+dec(cost.actual_whole_wrapper_seconds)===dec(cost.new_known_lower_bound_seconds)&&a.actual235.added_again===false&&a.actual235.Root_reported_counted_once===true);
 ok("baseline_accounting_whole_value_retained",eq(a.prior_baseline235_observation,J(bp("CURRENT_PREPARATION_ACCOUNTING.json"))));
 const expectedClosed=[["original231","625.078345715"],["first_preleaf231diag1","20.164131664"],["231diag1_transport02","634.730527989"],["original233","43.452643131"],["original234","31.383709097"]];
 for(const [scope,seconds]of expectedClosed){const z=a.latest_Root_reported_closed_events.find(x=>x.scope===scope);ok("latest_closed_cost_retained_"+scope,!!z&&z.whole_seconds===seconds&&z.already_included_once===true&&z.added_again===false);}
 ok("no_partial_locator_expansion",a.partial_locators_not_expanded_or_invented===true&&a.current_other_admissions_reported_by_Root.every(x=>x.selected_as_provider===false));
 ok("accounting_not_operative",a.current_operative_ledger===null&&a.status==="ROOT_REPORTED_OBSERVATION_ONLY_NOT_OPERATIVE_AUTHORITY");
 ok("history235_event_once",t.prior_accounting.historical_evidence.filter(x=>x.kind==="actual235_admitted_execution_control_baseline_not_selected_provider").length===1);
 const md=J("EXACT_METADATA_DELTA.json");
 function apply(v,m,reverse){let x=JSON.parse(JSON.stringify(v));for(const z of reverse?[...m.operations].reverse():m.operations){const present=reverse?z.before_present:z.after_present,val=reverse?z.before:z.after;if(!z.path.length){x=JSON.parse(JSON.stringify(val));continue;}let p=x;for(const k of z.path.slice(0,-1))p=p[k];if(present)p[z.path.at(-1)]=JSON.parse(JSON.stringify(val));else delete p[z.path.at(-1)];}for(const z of m.order_groups){let p=x;for(const k of z.path.slice(0,-1))p=p[k];const obj=z.path.length?p[z.path.at(-1)]:x,ordered={};for(const k of reverse?z.before:z.after)ordered[k]=obj[k];if(z.path.length)p[z.path.at(-1)]=ordered;else x=ordered;}return JSON.stringify(x,null,2)+"\n";}
 for(const m of md.documents){ok("metadata_old_pin_"+m.path,eq(fp(m.baseline_path),m.baseline));ok("metadata_current_pin_"+m.path,eq(fp(m.path),m.current));ok("metadata_exact_raw_forward_"+m.path,apply(J(m.baseline_path),m,false)===files[m.path]);ok("metadata_exact_raw_inverse_"+m.path,apply(J(m.path),m,true)===files[m.baseline_path]);}
 ok("metadata10_exact_operation_totals",md.documents.length===10&&md.operation_count===md.documents.reduce((n,x)=>n+x.operations.length,0)&&md.order_group_count===md.documents.reduce((n,x)=>n+x.order_groups.length,0));
 ok("execution_zero",Object.values(inp.execution).every(x=>x===0));
 return{schema:"p196-sole238-author-current-control-comparisons-v1",status:rows.every(x=>x.pass)?"PASS_AUTHOR_DATA_ONLY":"FAILED_AUTHOR_COMPARISON",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),records:rows,source_or_author_math_suite_execution:0,prior_control_suite_execution:0,native_controller_helper_provider_probe_ref_execution:0};
}