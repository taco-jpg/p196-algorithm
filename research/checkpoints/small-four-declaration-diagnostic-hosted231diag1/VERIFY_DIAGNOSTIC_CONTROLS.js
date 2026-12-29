function verifyDiagnosticControls(files,H){
 const rows=[];const check=(id,ok,detail)=>rows.push({id,pass:!!ok,detail});
 const J=p=>JSON.parse(files[p]);const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
 const equal=(a,b)=>stable(a)===stable(b);
 const bodyMap=J("BASELINE231_BODY_MAP.json").map, base={};
 for(const [p,q]of Object.entries(bodyMap)){base[p]=files[q];check("baseline_body_"+p,typeof files[q]==="string",q);}
 check("baseline63_exact_map_count",Object.keys(base).length===63);
 const r=files["HOSTED_RUNNER.py"],w=files["HOSTED_WORKFLOW.yml.txt"],delta=J("EXACT_CONTROLLER_DELTA.json");
 for(const [kind,current,old,groups]of [["runner",r,base["HOSTED_RUNNER.py"],delta.runner_groups],["workflow",w,base["HOSTED_WORKFLOW.yml.txt"],delta.workflow_groups]]){
  check(kind+"_baseline_pin",same(H.fingerprint(old),delta["baseline_"+kind]));
  check(kind+"_current_pin",same(H.fingerprint(current),delta["current_"+kind]));
  let x=old;
  for(const [i,g]of groups.entries()){check(kind+"_forward_"+i,x.split(g.before).length-1===g.occurrences,g.id);x=x.split(g.before).join(g.after);}
  check(kind+"_whole_forward",x===current);
  for(const [i,g]of [...groups].reverse().entries()){check(kind+"_inverse_"+i,x.split(g.after).length-1===g.occurrences,g.id);x=x.split(g.after).join(g.before);}
  check(kind+"_whole_inverse",x===old);
 }
 function span(s,a,b){const i=s.indexOf(a),j=s.indexOf(b,i+a.length);return i>=0&&j>i?s.slice(i,j):null;}
 const protectedSpans=[
 ["constants","STANDARD_PINS = ","class VerificationError"],
 ["filesystem_hash_helpers","class VerificationError","def validate_closed_manifest"],
 ["closure_validator","def validate_closed_manifest","def parse_queries"],
 ["query_parser","def parse_queries","class Run:"],
 ["save_lease_download_stage","    def save(self):","    def restore_providers"],
 ["provider_restorer","    def restore_providers","    def execute(self):"],
 ["unchanged_setup","    def execute(self):","        verified_paths = []"],
 ["failure_hook","def emit_leaf_failure_excerpt","def emit_public_admitted_evidence"]
 ];
 for(const [id,a,b]of protectedSpans){
  let current=span(r,a,b),old=span(base["HOSTED_RUNNER.py"],a,b);
  if(id==="provider_restorer")current=span(r,a,"    def capture_diagnostic_marker(");
  if(id==="unchanged_setup")current=span(r,a,"        diagnostic_objects = ");
  check("unchanged_"+id,old!==null&&current===old);
 }
 const bf=span(base["HOSTED_WORKFLOW.yml.txt"],"          def fetch(","          save()\n          try:");
 check("unchanged_bootstrap_fetch",bf!==null&&span(w,"          def fetch(","          save()\n          try:")===bf);
 const source=files["source/OneEightLow111SmallFourFiniteExit.lean.txt"],original=files["reference/diagnostic_source_packet/original/OneEightLow111SmallFourFiniteExit.lean.txt"];
 const recipe=J("reference/diagnostic_source_packet/MARKER_INSERTION_RECIPE.json"),records=J("DIAGNOSTIC_MARKER_RECORDS.json");
 let stripped=source,rebuilt="",position=0;
 for(const [i,m]of recipe.insertions.entries()){
  check("marker_unique_"+i,stripped.split(m.text).length===2);
  check("marker_order_"+i,m.sequence===i&&m.position>=position);
  check("marker_exact_record_"+i,m.record===records[i]);
  check("marker_flushed_"+i,m.text.includes('handle.putStrLn ')&&m.text.includes('handle.flush')&&m.text.includes('IO.FS.Mode.append')&&m.text.includes('"P196_SMALL_FOUR_231_DECLARATION_PROGRESS.jsonl"'));
  stripped=stripped.replace(m.text,"");rebuilt+=original.slice(position,m.position)+m.text;position=m.position;
 }
 rebuilt+=original.slice(position);
 check("source39_exact_forward",recipe.insertions.length===39&&rebuilt===source);
 check("source39_exact_inverse",stripped===original);
 check("original_source_pin",H.fingerprint(original).git_blob_sha1==="4ff695d9dcdc9a012815426849537d570baa3fd9");
 check("marked_source_pin",H.fingerprint(source).git_blob_sha1==="74f9b3950eb82ccc7be29a0ebf340b24c5e24780");
 check("audit_original_whole",files["source/OneEightLow111SmallFourFiniteExitAudit.lean.txt"]===base["source/OneEightLow111SmallFourFiniteExitAudit.lean.txt"]);
 const phases=recipe.insertions.map(x=>x.phase);
 check("eighteen_original_before_after",phases.filter(x=>x==="BEFORE_DECLARATION").length===18&&phases.filter(x=>x==="AFTER_DECLARATION").length===18);
 check("marker_complete_records_fit8192",records.reduce((n,x)=>n+H.fingerprint(x+"\n").bytes,0)<=8192);
 const inp=J("INPUT_BINDINGS.json"),t=J("ACTIVATION.TEMPLATE.json"),target=J("DIAGNOSTIC_TARGET.json"),q=J("QUERY_INVENTORY.json"),policy=J("DIAGNOSTIC_POLICY.json");
 check("ordered_target_same",same(inp.ordered_targets,[target]));
 const runnerTarget=r.match(/^TARGETS = (.+)$/m);
 check("runner_target_same",runnerTarget!==null&&same(JSON.parse(runnerTarget[1]),[target]));
 check("source_command_inventory",same(source.split(/\r?\n/).filter(x=>x.trimStart().startsWith("#")),target.source_commands)&&target.source_commands.length===45);
 check("six_original_stdout_queries",same(target.source_queries,JSON.parse(base["QUERY_INVENTORY.json"]).source_queries)&&target.source_queries.length===6);
 check("six_audit_queries_reference",same(target.audit_queries,JSON.parse(base["QUERY_INVENTORY.json"]).audit_queries)&&target.audit_queries.length===6);
 check("query_inventory_commands",same(q.source_commands,target.source_commands)&&q.ordered_outputs===6&&q.reference_only_audit_outputs===6);
 check("unselected_isolation",policy.optional_isolation_selected===false&&!r.includes("d5274b9457c92a1b4dc422d2ea1a0f5e769a432f"));
 check("policy_exact_metadata",same(inp.diagnostic_policy,policy)&&same(t.diagnostic_policy,policy));
 check("policy_scope",policy.scope_id==="231diag1"&&policy.compile_only===true&&policy.maximum_leaf_processes===1&&policy.default_replay===false&&policy.full_literal_audit===false&&policy.component_admission===false&&policy.marked_object_reuse===false);
 const execute=span(r,"    def execute(self):","    def finalize(self):");
 check("only_one_leaf_compile",execute.split('"leaf", "compile"').length-1===1&&!execute.includes('"leaf", "default_replay"')&&!execute.includes('"leaf", "full_literal_audit"'));
 check("stage_calls_two_tooling_one_compile",(execute.match(/self\.stage\(/g)||[]).length===3);
 check("strict_flags_unchanged",execute.includes('strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]'));
 check("fresh_cwd",execute.includes("source_root.mkdir()")&&w.includes("root.mkdir(exist_ok=False)")&&execute.includes("source_stat.st_uid == os.getuid()"));
 check("marker_absent_before_compile",execute.includes('require(not os.path.lexists(marker), "Diagnostic marker must be absent before launch")')&&execute.indexOf("not os.path.lexists(marker)")<execute.indexOf('"_diagnostic_compile"'));
 check("finally_capture",execute.includes("finally:\n            self.capture_diagnostic_marker(source_root)"));
 check("marked_object_separate",execute.includes('self.work / "diagnostic_objects"')&&execute.includes('module + ".marked.olean"')&&!execute.includes('component_verified_prefix"].append'));
 const cap=span(r,"    def capture_diagnostic_marker(","    def execute(self):");
 check("capture_exact_method",cap===files["MARKER_CAPTURE_METHOD.py.txt"]);
 check("capture_nofollow_owned_regular",cap.includes("os.O_NOFOLLOW")&&cap.includes("os.O_NONBLOCK")&&cap.includes("stat.S_ISREG")&&cap.includes("before.st_uid == os.getuid()"));
 check("capture_bounded8193_then8192",cap.includes("while read_bytes < limit + 1:")&&cap.includes("raw = raw_read[:limit]")&&policy.marker_max_bytes===8192);
 check("capture_original_bytes_preserved",cap.includes("exact_write(destination, raw)")&&cap.includes('raw.split(b"\\n")')&&cap.includes("partial = split[-1]"));
 check("capture_hash_base64",cap.includes('"bytes": len(raw), "sha256": sha_bytes(raw)')&&cap.includes('"git_blob_sha1": git_blob_sha1(raw)')&&cap.includes('base64.b64encode(raw).decode("ascii")'));
 check("capture_missing_partial_truncated_qualified",["MISSING","PRESERVED_PARTIAL_RECORD","BOUNDED_PREFIX_TRUNCATED","PRESERVED_BOUNDED_BYTES_ONLY","whole_file_preserved=whole","hotspot_or_cause_inferred"].every(x=>cap.includes(x)));
 check("capture_signal_preserved",(cap.match(/isinstance\(error, StoppedBySignal\)/g)||[]).length===2);
 const fin=span(r,"    def finalize(self):","def validate_activation(");
 check("finalizer_exact_body",fin===files["DIAGNOSTIC_FINALIZER.py.txt"]);
 check("all_admission_lists_empty",['self.report["component_verified_prefix"] = []','self.report["accepted_modules"] = []','self.report["generated_objects_preserved"] = []','self.report["canonical_pool_admission"] = False'].every(x=>fin.includes(x)));
 check("marked_objects_no_admission_reuse",fin.includes('"component_accepted": False, "reuse_allowed": False')&&fin.includes('"diagnostic_objects_preserved"'));
 check("final_input36_gate",fin.includes('len(self.report["restored_accepted_objects"]) == 36')&&fin.includes('"runtime_inputs_unchanged"] is True')&&fin.includes('self.report["final_input_integrity_errors"] = integrity_errors'));
 check("diagnostic_success_requires_one_compile",fin.includes('len(leaf_stages) == 1 and leaf_stages[0]["kind"] == "compile"')&&fin.includes('leaf_stages[0]["status"] == "PASS"'));
 const helper=span(r,"def emit_public_admitted_evidence(","def main(");
 check("approved_helper_exact",helper===files["PUBLIC_EVIDENCE_EXPORT.py"]&&H.fingerprint(helper).git_blob_sha1==="fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa");
 check("helper_zero_admitted_receipt",helper.includes("also transports the finalized receipt when no target was admitted")&&!helper.includes("if not admitted:"));
 check("helper_security_integrity_retained",["sanitize_receipt(original)",'receipt["final_input_integrity_errors"] == []','receipt["runtime_inputs_unchanged"] is True','receipt["accepted_provider_replays_started"] == 0','provider_file_exports": 0'].every(x=>helper.includes(x)));
 check("helper_postfinalization",r.indexOf("complete = run.finalize()")<r.indexOf("emit_public_admitted_evidence(\n                    evidence"));
 for(const [k,path]of Object.entries(inp.pin_paths))check("pin_"+k,typeof files[path]==="string"&&same(H.fingerprint(files[path]),inp.pins[k]),path);
 for(const p of ["ACCEPTED_OBJECT_IDENTITIES_52.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","STANDARD_LIBRARY_PINS.json","PARENT_CUSTODY_BINDINGS.json","accepted228/LEAN_VERIFICATION.redacted.json"])check("unchanged_whole_"+p,files[p]===base[p]);
 const identities=J("ACCEPTED_OBJECT_IDENTITIES_52.json"),closed=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json");
 check("providers_counts_52_36",identities.objects.length===52&&closed.objects.length===36);
 check("providers72parts",closed.objects.reduce((n,x)=>n+x.parts.length,0)===72);
 check("providers81937768bytes",closed.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===81937768);
 check("provider_rows_exact",equal(closed.objects,JSON.parse(base["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).objects));
 check("source_graph_current_source",same(J("SOURCE_IMPORT_CLOSURE.json").source,H.fingerprint(source)));
 check("source_graph_edges_exact",equal(J("SOURCE_IMPORT_CLOSURE.json").accepted_imports,JSON.parse(base["SOURCE_IMPORT_CLOSURE.json"]).accepted_imports)&&same(J("SOURCE_IMPORT_CLOSURE.json").direct_imports,["OneEightLow111SmallSurvivorSuccessor"]));
 check("resource_metadata_exact",equal(inp.resources,JSON.parse(base["INPUT_BINDINGS.json"]).resources)&&equal(t.limits,JSON.parse(base["ACTIVATION.TEMPLATE.json"]).limits));
 check("workflow14_13_1",w.includes("timeout-minutes: 14")&&w.includes("timeout-minutes: 13")&&w.includes("timeout-minutes: 1"));
 check("runner750_reserve30",r.includes("RUNNER_BUDGET_NS = 750 * 10**9")&&r.includes("FINAL_RESERVE_NS = 30 * 10**9"));
 check("fresh797",r.includes('task["owner"] == "bowen" and task["agentNumber"] == 797')&&t.required_actual_actor.agentNumber===797);
 check("disabled_template",t.enabled===false&&t.activation_id===null&&t.task===null&&t.approved_task_id===null&&t.current_control_review_pin===null);
 check("disabled_input_authority",Object.values(inp.authority).every(v=>v===null));
 check("operative_ledger_unset",t.prior_accounting.prior_consumed_seconds===null&&t.prior_accounting.all_column50_seconds===null&&t.prior_accounting.all_column50_known_lower_bound_seconds===null);
 check("current_lower_observation",inp.accounting.known_lower_bound_seconds==="6066.7231857739926"&&inp.accounting.exact_total_seconds===null);
 check("old70705_permanent_unknown",inp.accounting.old70705==="INTERRUPTED_UNKNOWN"&&inp.accounting.unknown_remainder==="UNQUANTIFIED");
 check("failed231_unknown_not_leafcharge",inp.accounting.original231.whole_wrapper_seconds===null&&inp.accounting.original231_leaf_charge_added===false&&inp.accounting.original231_whole_charge_unknown_not_zero===true);
 check("closed229_once",inp.accounting.failed229.whole_wrapper_seconds==="198.223804396"&&inp.accounting.failed229.must_not_add_again===true&&inp.accounting.failed229.publication==="735a2680785b2bb2b6cb4ec6cf99fcffbcc3580e");
 const md=J("EXACT_METADATA_DELTA.json");
 function apply(value,ops,reverse){let root=JSON.parse(JSON.stringify(value));for(const o of reverse?[...ops].reverse():ops){let par=root;for(const k of o.path.slice(0,-1))par=par[k];const key=o.path[o.path.length-1],exists=reverse?o.old_present:o.new_present,val=reverse?o.before:o.after;if(!o.path.length){root=val;}else if(exists)par[key]=JSON.parse(JSON.stringify(val));else delete par[key];}return root;}
 for(const d of md.documents){
  check("metadata_before_"+d.path,d.exact_text_before===base[d.path]&&same(H.fingerprint(d.exact_text_before),d.baseline));
  check("metadata_after_"+d.path,d.exact_text_after===files[d.path]&&same(H.fingerprint(d.exact_text_after),d.current));
  check("metadata_forward_"+d.path,equal(apply(JSON.parse(d.exact_text_before),d.operations,false),JSON.parse(d.exact_text_after)));
  check("metadata_inverse_"+d.path,equal(apply(JSON.parse(d.exact_text_after),d.operations,true),JSON.parse(d.exact_text_before)));
 }
 check("prefreeze_observations_retained",J("PREFREEZE_OBSERVATIONS.json").length===4);
 check("no_author_native_execution",Object.values(inp.execution).every(v=>v===0));
 return {schema:"p196-231diag1-current-author-control-results-v1",status:rows.every(x=>x.pass)?"PASS_AUTHOR_DATA_ONLY":"FAILED_AUTHOR_DATA",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),records:rows,old_suites_executed:0,source_proof_suite_executed:0,controller_helper_native_execution:0};
}
