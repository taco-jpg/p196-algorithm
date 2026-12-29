function verify233RepairControls(files,H){
 const rows=[],check=(id,pass,detail)=>rows.push({id,pass:!!pass,detail});
 const J=p=>JSON.parse(files[p]),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
 const equal=(a,b)=>stable(a)===stable(b);
 const bodyMap=J("BASELINE233_BODY_MAP.json"),map=bodyMap.map,base={};
 for(const[p,q]of Object.entries(map)){base[p]=files[q];check("old_body_"+p,typeof files[q]==="string"&&same(H.fingerprint(files[q]),bodyMap.original_body_pins[p]),q);}
 check("all103_baseline_bodies",Object.keys(base).length===103);
 const r=files["HOSTED_RUNNER.py"],w=files["HOSTED_WORKFLOW.yml.txt"],d=J("EXACT_CONTROLLER_DELTA.json");
 for(const[k,current,old,ops]of [["runner",r,base["HOSTED_RUNNER.py"],d.runner_groups],["workflow",w,base["HOSTED_WORKFLOW.yml.txt"],d.workflow_groups]]){
  check(k+"_old_pin",same(H.fingerprint(old),d["baseline_"+k]));check(k+"_new_pin",same(H.fingerprint(current),d["current_"+k]));
  let text=old;for(const[i,o]of ops.entries()){check(k+"_forward_occurrence_"+i,text.split(o.before).length-1===o.occurrences,o.id);text=text.split(o.before).join(o.after);}check(k+"_whole_forward",text===current);
  for(const[i,o]of [...ops].reverse().entries()){check(k+"_inverse_occurrence_"+i,text.split(o.after).length-1===o.occurrences,o.id);text=text.split(o.after).join(o.before);}check(k+"_whole_inverse",text===old);
 }
 check("six_runner_eight_workflow_groups",d.runner_groups.length===6&&d.workflow_groups.length===8);
 function span(s,a,b){const i=s.indexOf(a),j=s.indexOf(b,i+a.length);return i>=0&&j>i?s.slice(i,j):null;}
 const protectedSections=[
 ["resource_constants","STANDARD_PINS = ","class VerificationError"],
 ["hash_file_helpers","class VerificationError","def validate_closed_manifest"],
 ["provider_closure_validator","def validate_closed_manifest","def parse_queries"],
 ["ordered_query_parser","def parse_queries","class Run:"],
 ["save_lease_download","    def save(self):","    def native_environment("],
 ["native_environment_cleanup_stage_fetch","    def native_environment(","    def restore_providers("],
 ["exact_provider_restoration","    def restore_providers(","    def execute("],
 ["all_native_stages","    def execute(","    def finalize("],
 ["failure_hook","def emit_leaf_failure_excerpt","def emit_public_admitted_evidence"],
 ["public_helper","def emit_public_admitted_evidence","def main("]
 ];
 for(const[id,a,b]of protectedSections){const before=span(base["HOSTED_RUNNER.py"],a,b);check("unchanged_"+id,before!==null&&span(r,a,b)===before);}
 check("main_whole_unchanged",r.slice(r.indexOf("def main("))===base["HOSTED_RUNNER.py"].slice(base["HOSTED_RUNNER.py"].indexOf("def main(")));
 const oldFinalize=span(base["HOSTED_RUNNER.py"],"    def finalize(","def validate_activation(");
 check("finalization_only_status_changed",span(r,"    def finalize(","def validate_activation(").replace("PASS_SMALL_THREE_TRIPLE_NINE_FIRST_EXIT_REPAIR01_CORE","PASS_SMALL_THREE_TRIPLE_NINE_FIRST_EXIT_CORE")===oldFinalize);
 check("activation_only_status_changed",span(r,"def validate_activation(","def emit_leaf_failure_excerpt").replace("ROOT_APPROVED_SMALL_THREE_TRIPLE_NINE_FIRST_EXIT_REPAIR01_CORE_ACCEPTED_OBJECTS_ONLY","ROOT_APPROVED_SMALL_THREE_TRIPLE_NINE_FIRST_EXIT_CORE_ACCEPTED_OBJECTS_ONLY")===span(base["HOSTED_RUNNER.py"],"def validate_activation(","def emit_leaf_failure_excerpt"));
 check("bootstrap_retry_function_unchanged",span(w,"          def fetch(","          save()\n          try:")===span(base["HOSTED_WORKFLOW.yml.txt"],"          def fetch(","          save()\n          try:"));
 const inp=J("INPUT_BINDINGS.json"),t=J("ACTIVATION.TEMPLATE.json"),targets=JSON.parse(r.match(/^TARGETS = (.+)$/m)[1]);
 check("one_target",targets.length===1&&targets[0].module==="OneEightLow111SmallThreeTripleNineExit");
 check("target_metadata_exact",same(targets,inp.ordered_targets));
 const target=targets[0],source=files["source/OneEightLow111SmallThreeTripleNineExit.lean.txt"],audit=files["source/OneEightLow111SmallThreeTripleNineExitAudit.lean.txt"];
 check("source_current7bde",H.fingerprint(source).git_blob_sha1==="7bde3dce4ce6006b026645127ea9054314bd48c3"&&same([H.fingerprint(source).bytes,H.fingerprint(source).sha256],target.source_pin));
 check("source_genuine_peer_exact",source===files["reference/repair_source_peer/source/OneEightLow111SmallThreeTripleNineExit.lean"]);
 check("audit_current_a268",H.fingerprint(audit).git_blob_sha1==="a26828e8ae2eed004c2ffd0274a83239d8b84eca"&&audit===base["source/OneEightLow111SmallThreeTripleNineExitAudit.lean.txt"]);
 check("source_commands6",same(source.split("\n").filter(x=>x.trimStart().startsWith("#")),target.source_commands)&&target.source_commands.length===6);
 check("audit_commands6",same(audit.split("\n").filter(x=>x.trimStart().startsWith("#")),target.audit_commands)&&target.audit_commands.length===6);
 check("full_literals3",target.literal_declarations===3&&(audit.match(/^theorem literal_/gm)||[]).length===3);
 const oldTarget=JSON.parse(base["HOSTED_RUNNER.py"].match(/^TARGETS = (.+)$/m)[1])[0];
 for(const k of ["source_imports","source_queries","source_commands","audit_imports","audit_queries","audit_commands","audit_pin","audit_git_sha1","literal_declarations"])check("unchanged_target_"+k,same(target[k],oldTarget[k]));
 check("source_current80_9_authority",target.source_review_blob==="475f7950f255240d46a4a7c0f360b7c392985c49"&&target.source_peer_descriptor==="c24022b1ad2bb8514bc5e781ea302177df9ca8bb");
 check("root_source_publication",target.source_origin_commit==="83eb9a5b862c70aff115446151edadf49b71f381");
 const ca=J("CURRENT_SOURCE_AUTHORITY.json");
 check("composite_prior165_current80",ca.current_comparisons===80&&ca.current_assessments===9&&ca.prior_authority.comparisons===165&&ca.prior_authority.assessments===20&&ca.source_suite_rerun===0);
 check("new_controls_not_self_approved",ca.current_control_author==="/root/cap_continuation"&&ca.independence.includes("requires Root"));
 const sourceDelta=J("reference/repair_source_peer/PROOF_DELTA.json");check("source_delta_reused_without_execution",sourceDelta.operations.length===3&&sourceDelta.current_source.git_blob_sha1===target.source_git_sha1);
 for(const[k,p]of Object.entries(inp.pin_paths))check("pin_join_"+k,typeof files[p]==="string"&&same(H.fingerprint(files[p]),inp.pins[k]),p);
 const bm=J("BASELINE_ACTUAL_CONTROL_BINDINGS.json");
 check("actual233_runner_same",files["reference/actual233/HOSTED_RUNNER.py"]===base["HOSTED_RUNNER.py"]&&bm.original_runner_matches_complete_reviewed_candidate===true);
 check("actual233_workflow_same",files["reference/actual233/HOSTED_WORKFLOW.yml.txt"]===base["HOSTED_WORKFLOW.yml.txt"]&&bm.original_workflow_matches_complete_reviewed_candidate===true);
 check("actual233_head",bm.actual_run.head==="cd31ba0129f19ae26045630b5d9ba45247ee63a5"&&bm.actual_run.run_id===52545538974);
 check("prior_control_peer_c011_exact",H.fingerprint(files["reference/original233_control_peer/INDEPENDENT_CURRENT_CONTROL_REVIEW.json"]).git_blob_sha1==="c011bdfba37f9163117648d57c587482db9fffbb");
 check("prior582_16_not_rerun",bm.prior582_comparisons_and16_assessments_reused===true&&bm.old_suite_rerun===false);
 for(const p of ["ACCEPTED_OBJECT_IDENTITIES_52.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","STANDARD_LIBRARY_PINS.json","PUBLIC_EVIDENCE_EXPORT.py","PARENT_CUSTODY_BINDINGS.json","accepted228/LEAN_VERIFICATION.redacted.json"])check("whole_unchanged_"+p,files[p]===base[p]);
 const ids=J("ACCEPTED_OBJECT_IDENTITIES_52.json"),closed=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),graph=J("SOURCE_IMPORT_CLOSURE.json");
 check("counts52_36",ids.objects.length===52&&closed.objects.length===36);
 check("parts72",closed.objects.reduce((n,x)=>n+x.parts.length,0)===72);
 check("raw81937768",closed.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===81937768);
 check("parent228_only",same(graph.direct_imports,["OneEightLow111SmallSurvivorSuccessor"]));
 check("provider_graph_unchanged",same(graph.accepted_imports,JSON.parse(base["SOURCE_IMPORT_CLOSURE.json"]).accepted_imports)&&same(graph.topological_order,JSON.parse(base["SOURCE_IMPORT_CLOSURE.json"]).topological_order));
 check("new_graph_source_correct",same(graph.source,H.fingerprint(source)));
 check("no_target_provider",!closed.objects.some(x=>x.module===target.module));
 check("all_six_count_joins",same(inp.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
 check("runtime_pins_and_count",J("STANDARD_LIBRARY_PINS.json").files.length===1471&&files["STANDARD_LIBRARY_PINS.json"]===base["STANDARD_LIBRARY_PINS.json"]&&same(inp.runtime,JSON.parse(base["INPUT_BINDINGS.json"]).runtime));
 check("resources_exact",same(inp.resources,JSON.parse(base["INPUT_BINDINGS.json"]).resources)&&same(t.limits,JSON.parse(base["ACTIVATION.TEMPLATE.json"]).limits));
 check("600cpu_wall",r.includes('"cpu_seconds": 600')&&r.includes('"wall_seconds": 600')&&r.includes("resource.setrlimit(resource.RLIMIT_CPU, (600, 600))"));
 check("750wrapper_30reserve",r.includes("RUNNER_BUDGET_NS = 750 * 10**9")&&r.includes("FINAL_RESERVE_NS = 30 * 10**9"));
 check("14_13_workflow",w.includes("timeout-minutes: 14")&&w.includes("timeout-minutes: 13"));
 check("unchanged_three_leaf_stages",(span(r,"    def execute(","    def finalize(").match(/"leaf",/g)||[]).length===3);
 check("same_object_two_postchecks",(r.match(/require\(fingerprint\(target\) == pin,/g)||[]).length===2);
 check("fresh797_exact_guard",r.includes('task["owner"] == "bowen" and task["agentNumber"] == 797'));
 check("template_disabled",t.enabled===false&&t.task===null&&t.activation_id===null&&t.approved_task_id===null&&t.current_control_review_pin===null);
 check("input_null_authority",Object.values(inp.authority).every(x=>x===null));
 check("no_operative_ledger",t.prior_accounting.all_column50_known_lower_bound_seconds===null&&t.prior_accounting.prior_consumed_seconds===null&&t.prior_accounting.all_column50_seconds===null);
 check("distinct_root_and_workflow",inp.proposed_root.endsWith("hosted233-repair01")&&inp.proposed_workflow.endsWith("core-repair01.yml")&&r.includes(inp.proposed_root)&&w.includes(inp.proposed_root)&&w.includes(inp.proposed_workflow));
 check("workflow_runner_pins",w.split(H.fingerprint(r).sha256).length-1===2&&t.approved_runner_sha256===H.fingerprint(r).sha256&&t.approved_workflow_sha256===H.fingerprint(w).sha256);
 const fail=J("ORIGINAL233_FAILURE_CUSTODY.json"),a=J("CURRENT_PREPARATION_ACCOUNTING.json");
 check("original233_failure_exact",fail.compile_returncode===1&&fail.admitted===0&&fail.replay==="UNRUN"&&fail.full_literal_audit==="UNRUN");
 check("original233_whole_unknown",fail.whole_wrapper_seconds===null&&fail.complete_raw_receipt===null&&fail.whole_cost_unknown_not_zero===true);
 check("original233_leaf_not_added",fail.leaf_seconds==="8.845073793"&&fail.leaf_is_not_whole_wrapper===true&&fail.leaf_added_to_accounting===false);
 check("raw_log_not_fabricated",fail.source_log_bytes_read_by_hook===6075&&fail.rendered_excerpt_bytes===6074&&fail.raw_log===null&&fail.raw_log_reconstructed===false);
 check("DATA233_pending_exact",fail.DATA233_recovery_preparation==="ba94579e3201a2ce1f4ca4f4a01e69aa3f1462e8");
 check("current_lower6108",a.known_lower_bound_seconds==="6108.5190491919926"&&a.exact_total_seconds===null);
 check("unknown70705_retained",a.old70705==="INTERRUPTED_UNKNOWN"&&a.unknown_remainder==="UNQUANTIFIED");
 check("231403_no_retry_bypass",a.pending_original231_DATA.reset_unix_seconds===1798557392&&a.pending_original231_DATA.retry_before_reset_allowed===false&&a.pending_original231_DATA.API_bypass===false);
 check("prior233_dependency_honest",t.original233_recovery_dependency.complete_receipt_pin===null&&t.original233_recovery_dependency.actual_whole_wrapper_seconds===null&&t.original233_recovery_dependency.disabled_while_unresolved===true&&t.original233_recovery_dependency.synthetic_numeric_cost_forbidden===true);
 const md=J("EXACT_METADATA_DELTA.json");
 function apply(v,ops,rev){let out=JSON.parse(JSON.stringify(v));for(const o of rev?[...ops].reverse():ops){let p=out;for(const k of o.path.slice(0,-1))p=p[k];const present=rev?o.old_present:o.new_present,value=rev?o.before:o.after,key=o.path.at(-1);if(o.path.length===0)out=value;else if(present)p[key]=JSON.parse(JSON.stringify(value));else delete p[key];}return out;}
 for(const d of md.documents){check("metadata_original_"+d.path,d.exact_text_before===base[d.path]&&same(H.fingerprint(d.exact_text_before),d.baseline));check("metadata_current_"+d.path,d.exact_text_after===files[d.path]&&same(H.fingerprint(d.exact_text_after),d.current));check("metadata_forward_"+d.path,equal(apply(JSON.parse(d.exact_text_before),d.operations,false),JSON.parse(d.exact_text_after)));check("metadata_inverse_"+d.path,equal(apply(JSON.parse(d.exact_text_after),d.operations,true),JSON.parse(d.exact_text_before)));}
 check("no_native_source_oldsuite_actions",Object.values(inp.execution).every(x=>x===0));
 return{schema:"p196-233repair01-author-current-control-comparisons-v1",status:rows.every(x=>x.pass)?"PASS_AUTHOR_DATA_ONLY":"FAILED_AUTHOR_COMPARISON",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),records:rows,old582_control_suite:0,source165_80_suites:0,controller_native_helper_execution:0};
}
