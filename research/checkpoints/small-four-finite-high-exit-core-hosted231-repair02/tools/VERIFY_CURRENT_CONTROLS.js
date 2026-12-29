function verifyCurrent231Repair02(files,H) {
 const rows=[];
 const add=(id,pass,details)=>{rows.push({id,pass:!!pass,...(details===undefined?{}:{details})});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const parse=p=>JSON.parse(files[p]);
 const fp=p=>H.fingerprint(files[p]);
 const base=p=>"history/executed231repair01/"+p;
 const delta=parse("EXACT_CONTROLLER_DELTA.json");
 function transform(text,groups,reverse) {
   const sequence=reverse?[...groups].reverse():groups;
   for(const g of sequence) {
     const from=reverse?g.after:g.before,to=reverse?g.before:g.after;
     if(text.split(from).length-1!==g.occurrences)throw Error("Exact span count:"+g.id);
     text=text.split(from).join(to);
   }
   return text;
 }
 for(const [kind,path]of [["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"]]) {
   const d=delta[kind];
   add(kind+".current_pin",eq(fp(path),d.after));
   add(kind+".baseline_pin",eq(fp(base(path)),d.before));
   add(kind+".full_forward",transform(files[base(path)],d.groups,false)===files[path]);
   add(kind+".full_inverse",transform(files[path],d.groups,true)===files[base(path)]);
   for(const g of d.groups)add(kind+".exact_span."+g.id,typeof g.before==="string"&&typeof g.after==="string"&&g.before!==g.after&&g.occurrences>=1);
 }
 const R=files["HOSTED_RUNNER.py"],W=files["HOSTED_WORKFLOW.yml.txt"],I=parse("INPUT_BINDINGS.json"),A=parse("ACTIVATION.TEMPLATE.json"),S=parse("PREPARATION_SCOPE.json"),T=I.ordered_targets[0];
 function pyData(s) {
   let o="",q=false,e=false;
   for(let i=0;i<s.length;){const c=s[i];if(q){o+=c;if(e)e=false;else if(c==="\\")e=true;else if(c==='"')q=false;i++;continue;}if(c==='"'){q=true;o+=c;i++;continue;}const m=s.slice(i).match(/^(None|True|False)\b/);if(m){o+={None:"null",True:"true",False:"false"}[m[1]];i+=m[1].length;}else{o+=c;i++;}}
   return JSON.parse(o);
 }
 const targetLine=R.split("\n").find(s=>s.startsWith("TARGETS = "));
 add("targets.python_literal_exact",eq(pyData(targetLine.slice(10)),I.ordered_targets));
 add("scope.sole_target",I.ordered_targets.length===1&&T.module==="OneEightLow111SmallFourFiniteExit"&&eq(A.target_order,[T.module]));
 add("scope.fresh_paths",R.includes('PACKET = "'+I.proposed_root+'"')&&I.proposed_root.endsWith("231-repair02")&&S.proposed_root===I.proposed_root&&S.proposed_workflow===I.proposed_workflow&&W.includes(I.proposed_root)&&W.includes(I.proposed_workflow));
 add("scope.new_schema",R.includes(I.native_result_schema)&&I.native_result_schema==="p196-small-four-finite-high-exit-native231-repair02-result-v1");
 add("scope.pass_name",R.includes('"PASS_SMALL_FOUR_FINITE_HIGH_EXIT_REPAIR02_CORE"'));
 add("scope.activation_status",R.includes('"ROOT_APPROVED_SMALL_FOUR_FINITE_HIGH_EXIT_REPAIR02_CORE_ACCEPTED_OBJECTS_ONLY"'));
 add("scope.ids",A.scope_id===I.scope_id&&I.scope_id===S.scope_id&&I.scope_id==="231repair02");
 add("scope.three_gate_not_diagnostic",S.diagnostic_mode===false&&S.accepted_provider_changes===0&&S.provider_verification===0&&I.reused_control_baseline.diagnostic_mode_used===false);
 for(const [name,path]of Object.entries(I.pin_paths))add("input_pin."+name,typeof files[path]==="string"&&eq(fp(path),I.pins[name]),path);
 add("source.exact_reviewed_f7d2",T.source_git_sha1==="f7d2a14756aa87a37946a174e4c14365c760da56"&&eq(T.source_pin,[30121,"bbbf68559da0a651e38e0a96febe299ea4b744d80586712ab3e147f7a742c075"]));
 add("audit.exact65c",T.audit_git_sha1==="65c19c0485990942bab6c94a4d57dda036647a63"&&files[I.pin_paths.full_literal_audit]===files["source/OneEightLow111SmallFourFiniteExitAudit.lean.txt"]);
 add("source.origin_publication",T.source_origin_commit==="cba7531a46dfe55203e70973b796013fec1adc64");
 add("source.final_peer",T.source_review_blob==="fb8f6826ed34f781032eb6e4b1b446650ce15158"&&T.source_peer_descriptor==="3db4e99f50c83871f59fa7cf604bab39042804c2");
 add("source.sole_accepted228_import",eq(T.source_imports,["OneEightLow111SmallSurvivorSuccessor"]));
 const oldTarget=pyData(files[base("HOSTED_RUNNER.py")].split("\n").find(s=>s.startsWith("TARGETS = ")).slice(10))[0];
 for(const key of ["module","source_imports","audit_pin","audit_git_sha1","audit_imports","source_commands","source_queries","audit_commands","audit_queries","literal_declarations"])add("query_scope_unchanged."+key,eq(T[key],oldTarget[key]));
 for(const [kind,path]of [["source",I.pin_paths.source],["audit",I.pin_paths.full_literal_audit]]) {
   const commands=files[path].split("\n").map(s=>s.trim()).filter(s=>/^#(?:check|print axioms)\s/.test(s));
   add(kind+".ordered_commands",eq(commands,T[kind+"_commands"]));
   add(kind+".six_outputs",commands.length===6&&commands.filter(s=>s.startsWith("#check ")).length===3&&commands.filter(s=>s.startsWith("#print axioms ")).length===3);
 }
 const Q=parse("QUERY_EXPECTATIONS.json");
 add("queries.full_literals_arities",Q.full_literals===3&&eq(Q.public_arities,[18,18,17])&&eq(Q.literal_arities,[18,18,17]));
 const identities=parse("ACCEPTED_OBJECT_IDENTITIES_52.json"),manifest=parse("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),graph=parse("SOURCE_IMPORT_CLOSURE.json");
 const graphOld=parse(base("SOURCE_IMPORT_CLOSURE.json"));
 add("counts.recorded52",identities.objects.length===52&&I.count_joins.historical===52&&R.includes('len(recorded) == 52'));
 add("counts.selected36",graph.topological_order.length===36&&I.count_joins.selected===36&&R.includes('len(SELECTED_PROVIDERS) == 36'));
 add("counts.carriers36",manifest.objects.length===36&&I.count_joins.carriers===36&&R.includes('len(carriers) == 36'));
 add("counts.restored36",I.count_joins.restored===36&&R.includes('len(self.provider_paths) == 36'));
 add("counts.finalized36",I.count_joins.finalized===36&&R.includes('len(self.report["restored_accepted_objects"]) == 36'));
 add("counts.authority36",I.count_joins.authority===36&&A.provider_restoration.accepted_modules===36&&R.includes('"accepted_modules": 36'));
 add("counts.72_parts",manifest.objects.reduce((n,r)=>n+r.parts.length,0)===72&&graph.encoded_parts===72);
 add("counts.81937768_bytes",manifest.objects.reduce((n,r)=>n+r.expected_object.bytes,0)===81937768&&graph.total_object_bytes===81937768);
 add("closure.complete",manifest.complete===true&&manifest.unresolved.length===0&&graph.all_selected_reachable===true&&I.provider_selection.unresolved.length===0);
 for(const key of ["direct_imports","topological_order","accepted_imports","selected_total","total_object_bytes","encoded_parts"])add("closure.unchanged."+key,eq(graph[key],graphOld[key]));
 add("closure.same_manifest_and_identity",fp("CLOSED_ACCEPTED_OBJECT_MANIFEST.json").git_blob_sha1===""+parse(base("INPUT_BINDINGS.json")).pins.closed36.git_blob_sha1&&fp("ACCEPTED_OBJECT_IDENTITIES_52.json").git_blob_sha1===parse(base("INPUT_BINDINGS.json")).pins.identity52.git_blob_sha1);
 add("resources.exact_baseline",eq(I.resources,parse(base("INPUT_BINDINGS.json")).resources)&&eq(A.limits,I.resources));
 add("resources.original_envelope",I.resources.cpu_seconds===600&&I.resources.wall_seconds===600&&I.resources.memory_bytes===8589934592&&I.runner_budget_seconds===750&&I.final_reserve_seconds===30&&I.job_minutes===14&&I.step_minutes===13);
 add("runtime.exact_baseline",eq(I.runtime,parse(base("INPUT_BINDINGS.json")).runtime));
 add("helper.exact_baseline",I.pins.public_evidence_helper.git_blob_sha1===parse(base("INPUT_BINDINGS.json")).pins.public_evidence_helper.git_blob_sha1&&I.pins.failure_excerpt.git_blob_sha1===parse(base("INPUT_BINDINGS.json")).pins.failure_excerpt.git_blob_sha1);
 add("activation.disabled",A.enabled===false&&A.activation_id===null&&A.approved_preparation_commit===null&&A.approved_task_id===null&&A.task===null&&A.current_control_review_pin===null);
 add("activation.fresh_dedup",Object.values(A.deduplication).every(v=>v===null));
 add("activation.exact797",A.required_actual_actor.owner==="bowen"&&A.required_actual_actor.agentNumber===797&&R.includes('task["agentNumber"] == 797'));
 add("activation.unknown70705",A.prior_accounting.prior_consumed_seconds===null&&A.prior_accounting.all_column50_seconds===null&&A.prior_accounting.all_column50_known_lower_bound_seconds===null&&A.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&A.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
 add("activation.no_operative_authority",Object.values(I.authority).every(v=>v===null)&&!Object.hasOwn(files,"ACTIVATION.json")&&S.current_control_peer===null&&S.Root_grant===null&&S.activation===null);
 add("activation.runner_and_workflow_pins",A.approved_runner_sha256===fp("HOSTED_RUNNER.py").sha256&&A.approved_workflow_sha256===fp("HOSTED_WORKFLOW.yml.txt").sha256&&W.split(fp("HOSTED_RUNNER.py").sha256).length-1===2);
 add("activation.closed_manifest_pin",eq(A.closed_manifest_pin,[fp("CLOSED_ACCEPTED_OBJECT_MANIFEST.json").bytes,fp("CLOSED_ACCEPTED_OBJECT_MANIFEST.json").sha256]));
 const actual=parse("BASELINE_ACTUAL_CONTROL_BINDINGS.json"),hist=parse("CLOSED_231_FAILURE_HISTORY.json"),acc=parse("CURRENT_PREPARATION_ACCOUNTING.json");
 add("baseline.actually_executed231r1",actual.actual_run===52574863327&&actual.actual_head==="cf93c40b79d8b5272d3b2c1c325687b78a678bc1"&&actual.full_runner.git_blob_sha1==="9d96c91a194dbbb3637ab50bee6c65e9b8b6f444");
 add("baseline.genuine473_not_repeated",actual.genuine_control_review.git_blob_sha1==="d9a549324793c4e19b47df097a8ff5904cb338d9"&&actual.prior_control_comparisons===473&&actual.prior_control_assessments===16&&actual.prior_control_suite_repeated===false);
 add("baseline.failure_no_admission",actual.baseline_source_admitted===false&&actual.diagnostic_mode_used_as_admission_baseline===false);
 const costs=acc.closed_231_events;
 add("costs.four_distinct_closed",costs.original231==="625.078345715"&&costs.first_preleaf231diag1==="20.164131664"&&costs.diagnostic_transport02==="634.730527989"&&costs.original231repair01==="543.600660893"&&costs.all_already_included_once===true&&costs.charges_added_by_preparer===0);
 add("costs.historical8998_no_exact_total",acc.known_lower_bound_seconds==="8998.3083945649926"&&acc.exact_total_seconds===null&&acc.current_operative_ledger===null&&acc.old70705==="INTERRUPTED_UNKNOWN");
 add("costs.leaf_included_not_added",hist.original231repair01.leaf_seconds_included_not_added==="512.527776287"&&hist.original231repair01.whole_original_charge_seconds==="543.600660893"&&hist.original231repair01.counted_once===true);
 add("failure.complete_log_pin",fp("failure/original231repair01/COMPILE.log").git_blob_sha1==="572099a6d8568861f8d8611df0feb67e48e0222a"&&fp("failure/original231repair01/COMPILE.log").bytes===17513);
 add("failure.opaque_receipt_pin",fp("failure/original231repair01/LEAN_VERIFICATION.redacted.json").git_blob_sha1==="bbad275d88b6242e0842b3054a5ff6f17f0cb6ab"&&actual.raw_native_receipt_parsed_or_reserialized===false);
 add("failure.original3_events_exact",["original231","first_preleaf","diagnostic_retry"].every(k=>eq(hist[k],parse(base("CLOSED_231_FAILURE_HISTORY.json"))[k])));
 const meta=parse("EXACT_METADATA_DELTA.json");
 const utility=(0,eval)(files["tools/EXACT_JSON_METADATA_DELTA.js"]+"\nexactJsonDelta");
 for(const d of meta.documents) {
   const got=utility(files[base(d.path)],files[d.path]);
   add("metadata.forward."+d.path,got.exact_forward&&eq(got.operations,d.operations)&&eq(got.key_order_groups,d.key_order_groups));
   add("metadata.inverse."+d.path,got.exact_inverse&&eq(fp(base(d.path)),d.before)&&eq(fp(d.path),d.after));
 }
 add("execution.none",Object.values(I.execution).every(v=>v===0||v===false));
 return {schema:"p196-current231repair02-author-bounded-control-observations-v1",role:"AUTHOR_DATA_NOT_GENUINE_CURRENT_CONTROL_REVIEW",scope:"Only new exact delta, current bindings, six count joins and preserved actual failure/accounting; previous473/16 and source124/17 not rerun.",checks:rows,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,old_control_suite_rerun:false,source_suite_rerun:false,native_or_provider_execution:false};
}

