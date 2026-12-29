function verify228Controls(files,H) {
 const out=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p=H.fingerprint;
 function check(label,pass,evidence){out.push({label,pass:!!pass,...(evidence===undefined?{}:{evidence})});}
 const get=path=>JSON.parse(files[path]),base=path=>files["reference/baseline223/"+path];
 const r=files["HOSTED_RUNNER.py"],w=files["HOSTED_WORKFLOW.yml.txt"],oldr=base("HOSTED_RUNNER.py"),oldw=base("HOSTED_WORKFLOW.yml.txt");
 const delta=get("EXACT_CONTROLLER_DELTA.json"),input=get("INPUT_BINDINGS.json"),t=get("ACTIVATION.TEMPLATE.json"),g=get("SOURCE_IMPORT_CLOSURE.json"),m=get("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),ids=get("ACCEPTED_OBJECT_IDENTITIES_51.json"),q=get("QUERY_INVENTORY.json"),history=get("PRESERVED_HISTORY.json"),accounting=get("CURRENT_ACCOUNTING_OBSERVATION.json");
 const oldIds=JSON.parse(base("ACCEPTED_OBJECT_IDENTITIES_50.json")),oldManifest=JSON.parse(base("CLOSED_ACCEPTED_OBJECT_MANIFEST.json")),oldGraph=JSON.parse(base("SOURCE_IMPORT_CLOSURE.json")),oldInput=JSON.parse(base("INPUT_BINDINGS.json")),oldTemplate=JSON.parse(base("ACTIVATION.TEMPLATE.json"));
 const module="OneEightLow111SmallSurvivorSuccessor",parent="OneEightLow111FifteenSixReduction",name="same_small_low110_surviving_next_support";
 const source=files["source/"+module+".lean.txt"],audit=files["source/"+module+"Audit.lean.txt"];
 check("source_complete_original_pin",eq(p(source),{bytes:14257,sha256:"8f725f907849a2699077144da82dd70ce9acf8dd0b50ebd016e5a0b3fdddd9bb",git_blob_sha1:"5f66930b6c62b6fec04ec0d60e4059fd7faab1ee",mode:"100644"}));
 check("audit_complete_original_pin",eq(p(audit),{bytes:5634,sha256:"7bc74b91e55692bb45509d0bab9f1941cf2959ef9f31c828403d6cdc38c05df8",git_blob_sha1:"a7a035a93585db5c063a657a3c6ad6c4631e70c1",mode:"100644"}));
 check("current_source_peer_whole_pin",p(files["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1==="56d4dc5cc9d49adf61fcb552806d812e68346442");
 check("source_peer_status_reused",get("reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json").status==="PASS_SOURCE_ONLY_NATIVE_PENDING"&&input.reused_source_peer.comparisons===116&&input.reused_source_peer.assessments===18);
 check("actually_executed_runner_baseline",p(oldr).git_blob_sha1==="d9cd8a455ee43463473f9e0655d5d429edcc7f70");
 check("actually_executed_workflow_baseline",p(oldw).git_blob_sha1==="bea3b1231fe1a2bae2f4c136e94d798c07d62f5f");
 function apply(raw,ops,inverse){for(const op of inverse?[...ops].reverse():ops){const a=inverse?op.after:op.before,b=inverse?op.before:op.after;if(raw.split(a).length-1!==op.count)throw Error("Operation preimage "+op.label);raw=raw.split(a).join(b);}return raw;}
 for(const [label,old,current,record,n]of [["runner",oldr,r,delta.runner,16],["workflow",oldw,w,delta.workflow,7]]) {
  check(label+"_group_count",record.operations.length===n);
  check(label+"_whole_forward",apply(old,record.operations,false)===current);
  check(label+"_whole_inverse",apply(current,record.operations,true)===old);
  check(label+"_before_pin",eq(record.before,p(old)));check(label+"_after_pin",eq(record.after,p(current)));
 }
 const J=new Function(files["METADATA_INVERSE_REFERENCE.js"]+";return {applyJsonDelta};")();
 check("metadata_nine_groups",delta.metadata.length===9);
 for(const d of delta.metadata){check(d.label+"_whole_metadata_forward",J.applyJsonDelta(files[d.before_path],d,false)===files[d.after_path]);check(d.label+"_whole_metadata_inverse",J.applyJsonDelta(files[d.after_path],d,true)===files[d.before_path]);}
 const newIdentity=ids.objects.at(-1),newCarrier=m.objects.at(-1);
 check("historical51_count",ids.objects.length===51&&new Set(ids.objects.map(x=>x.module)).size===51);
 check("old50_identity_rows_whole_exact",eq(ids.objects.slice(0,50),oldIds.objects));
 check("old34_carrier_rows_whole_exact",eq(m.objects.slice(0,34),oldManifest.objects));
 check("only221_new_identity",newIdentity.module===parent);
 check("only221_new_carrier",newCarrier.module===parent);
 check("provider_order_exact_old34_plus221",eq(g.topological_order,[...oldGraph.topological_order,parent]));
 check("selected35_unique",g.topological_order.length===35&&new Set(g.topological_order).size===35);
 check("source_sole221_import",eq([...source.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),[parent]));
 check("221_source_import208",eq([...files["accepted221/source/"+parent+".lean.txt"].matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),["OneEightLow111ZeroNineFiniteRun"]));
 check("old34_provider_edges_unchanged",Object.entries(oldGraph.accepted_imports).every(([n,deps])=>eq(g.accepted_imports[n],deps)));
 check("new221_edge208",eq(g.accepted_imports[parent],["OneEightLow111ZeroNineFiniteRun"]));
 const available=new Set(["Std"]);for(const n of g.topological_order){check("topological_"+n,g.accepted_imports[n].every(x=>available.has(x)));available.add(n);}
 const reached=new Set();function walk(n){if(n==="Std"||reached.has(n))return;reached.add(n);for(const dep of g.accepted_imports[n])walk(dep);}walk(parent);
 check("exact_minimal_reachability",eq([...reached].sort(),[...g.topological_order].sort()));
 check("manifest_provider_set_and_order",eq(m.objects.map(x=>x.module),g.topological_order));
 check("manifest_graph_exact",eq(m.accepted_imports,g.accepted_imports));
 check("no223_or228_provider",!g.topological_order.includes("OneEightLow111TripleNineFiniteRun")&&!g.topological_order.includes(module));
 check("identity221_object_original",newIdentity.bytes===3147640&&newIdentity.sha256==="60d024b8cc45a48e04872d2b5df4b41165e51a8795e3864b9ea3837157f55911"&&newIdentity.git_blob_sha1==="2580e8e2ff088692354c8ed20087901f7373464d");
 check("identity221_no_presence_invention",newIdentity.exists===null&&newIdentity.resolved_path===null&&newIdentity.binding_match===true&&newIdentity.symlink===false&&newIdentity.permissions===420);
 check("carrier221_expected_original",["bytes","sha256","git_blob_sha1","permissions"].every(k=>newCarrier.expected_object[k]===newIdentity[k]));
 const a221=get("accepted221/ROOT_COMPONENT_ADMISSION.json"),a223=get("accepted223/ROOT_COMPONENT_ADMISSION.json");
 check("221_genuine_admission_whole_pin",p(files["accepted221/ROOT_COMPONENT_ADMISSION.json"]).git_blob_sha1==="11ba739b66d273f31272d9dc966af0ba9bb15923");
 check("223_actual_baseline_admission_pin",p(files["accepted223/ROOT_COMPONENT_ADMISSION.json"]).git_blob_sha1==="4dbfa2d53d6a61619f3ecab4387cccd56b0ca69a");
 check("raw221_receipt_whole_pin_no_parse",p(files["accepted221/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1==="f321e34ce9cf780c6a5c98dbda49337034ae0798");
 check("raw223_receipt_whole_pin_no_parse",p(files["accepted223/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1==="808a1b4cc89c7a68aed58a4dd69dcf514546a306");
 check("221_admission_join",newCarrier.admission.git_blob_sha1===p(files["accepted221/ROOT_COMPONENT_ADMISSION.json"]).git_blob_sha1&&newCarrier.admission.actual_receipt.git_blob_sha1===p(files["accepted221/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1);
 check("221_transport_whole_pin",p(files["accepted221/OBJECT_TRANSPORT.json"]).git_blob_sha1==="20c81cd51a8622a120e6a8d66a07cbfe8f9c79ec");
 check("221_nine_original_parts",newCarrier.parts.length===9&&newCarrier.parts.every((x,i)=>x.order===i+1&&x.commit==="34a3b0cd8b1764b392ee2e79b79e4b1bd36594b5"&&/objects_encoded\/OneEightLow111FifteenSixReduction\.part\d{3}\.b64\.txt$/.test(x.path)));
 for(const row of m.objects){const old=ids.objects.find(x=>x.module===row.module);check("provider_original_binding_"+row.module,!!old&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>row.expected_object[k]===old[k]));}
 const rawBytes=m.objects.reduce((s,x)=>s+x.expected_object.bytes,0),parts=m.objects.reduce((s,x)=>s+x.parts.length,0);
 check("total62_parts",parts===62&&g.encoded_parts===62&&input.provider_selection.encoded_parts===62);
 check("total78043736_original_bytes",rawBytes===78043736&&g.total_object_bytes===78043736&&input.provider_selection.total_object_bytes===78043736);
 const counts={historical:51,selected:35,carriers:35,restored:35,finalized:35,authority:35};
 check("metadata_six_counts",eq(input.count_joins,counts)&&eq(get("COUNT_JOIN_EVIDENCE.json").counts,counts));
 for(const gate of get("COUNT_JOIN_EVIDENCE.json").gates){check("actual_count_gate_"+gate.name,r.split("\n")[gate.line-1]===gate.text&&gate.text.includes(gate.selector)&&gate.count===counts[gate.name]);}
 check("template35_provider_authority",eq(t.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:35,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
 check("exact_current797_assertion",r.split('task["owner"] == "bowen" and task["agentNumber"] == 797 and').length===2&&!r.includes('task["agentNumber"] == 516'));
 check("historical516_unchanged",oldr.includes('task["owner"] == "bowen" and task["agentNumber"] == 516 and')&&input.reused_control_baseline.historical_agent===516);
 check("metadata_current797",eq(t.required_actual_actor,{owner:"bowen",agentNumber:797,task:null,fence:null,expiresAt:null})&&eq(input.required_actual_actor,t.required_actual_actor));
 const expectedCommands=["#check "+name,"#print axioms "+name],expectedAudit=["#check literal_"+name,"#print axioms literal_"+name];
 check("source_command_inventory",eq(source.split("\n").filter(x=>x.trimStart().startsWith("#")),expectedCommands));
 check("audit_command_inventory",eq(audit.split("\n").filter(x=>x.trimStart().startsWith("#")),expectedAudit));
 check("audit_sole_target_import",eq([...audit.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),[module]));
 const target=input.ordered_targets[0];
 check("sole_target228",input.ordered_targets.length===1&&target.module===module&&eq(t.target_order,[module]));
 check("exact_source_query_names",eq(target.source_queries,[["check","P196.Research."+module+"."+name],["axioms","P196.Research."+module+"."+name]]));
 check("exact_audit_query_names",eq(target.audit_queries,[["check","P196.Research."+module+"Audit.literal_"+name],["axioms","P196.Research."+module+"Audit.literal_"+name]])&&audit.includes("namespace P196.Research."+module+"Audit"));
 check("one_literal17",target.literal_declarations===1&&[...audit.matchAll(/^(?:theorem|example)\s+(?:literal_[A-Za-z0-9_]+)?/gm)].length===1&&eq(q.public_arities,[17])&&eq(q.full_literal_arities,[17]));
 check("four_ordered_outputs",q.total_outputs===4&&target.source_queries.length===2&&target.audit_queries.length===2&&q.wrapper26_selected===false);
 check("runner_target_literal_matches_input",eq(JSON.parse(r.slice(r.indexOf("TARGETS = ")+10,r.indexOf("STANDARD_PINS = ")).trim()),input.ordered_targets));
 for(const [key,path]of Object.entries(input.pin_paths))check("whole_current_input_pin_"+key,eq(input.pins[key],p(files[path])));
 check("workflow_current_runner_sha_two",w.split(p(r).sha256).length-1===2);
 check("template_current_runner_and_workflow",t.approved_runner_sha256===p(r).sha256&&t.approved_workflow_sha256===p(w).sha256);
 check("recorded51_pin_threeway",t.physical_custody_sha256===p(files["ACCEPTED_OBJECT_IDENTITIES_51.json"]).sha256&&m.physical_custody_sha256===t.physical_custody_sha256&&r.includes('PHYSICAL_CUSTODY_GIT = "'+p(files["ACCEPTED_OBJECT_IDENTITIES_51.json"]).git_blob_sha1+'"'));
 check("full_closed_manifest_pin",eq(t.closed_manifest_pin,[p(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,p(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
 function body(raw,name,indent){const scope=indent===4?raw.slice(raw.indexOf("\nclass Run:")):raw;const prefix=" ".repeat(indent)+"def "+name+"(",start=scope.indexOf("\n"+prefix)+1;if(start<1)throw Error("Missing function "+name);const rest=scope.slice(start+1),re=new RegExp("\\n(?: {"+indent+"}def |class |def |if __name__)"),m=rest.match(re);return m?scope.slice(start,start+1+m.index):scope.slice(start);}
 for(const [name,indent] of [["parse_queries",0],["save",4],["remaining",4],["check_lease",4],["download",4],["native_environment",4],["stop_group",4],["stage",4],["fetch_source",4],["execute",4],["emit_leaf_failure_excerpt",0],["emit_public_admitted_evidence",0]])check("unchanged_complete_engine_"+name,body(r,name,indent)===body(oldr,name,indent));
 check("runtime_map_exact_baseline_pin",p(files["STANDARD_LIBRARY_PINS.json"]).git_blob_sha1==="126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6"&&get("STANDARD_LIBRARY_PINS.json").files.length===1471);
 check("limits_exact_actual223",eq(t.limits,oldTemplate.limits)&&eq(input.resources,oldInput.resources)&&t.runner_budget_seconds===750&&input.final_reserve_seconds===30&&input.job_minutes===14);
 check("mandatory_strict_flags",r.includes('strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]'));
 check("no_target_or_provider_extra_stage",body(r,"execute",4)===body(oldr,"execute",4)&&target.module!==parent&&t.maximum_new_targets===1);
 check("disabled_template",t.enabled===false&&t.task===null&&t.approved_task_id===null&&t.activation_id===null&&t.current_control_review_pin===null&&t.approved_preparation_commit===null);
 check("disabled_current_authority",Object.values(input.authority).every(x=>x===null));
 check("no_native_or_old_suites",Object.values(input.execution).every(x=>x===0));
 check("fresh_dedup_unset",t.deduplication.selected_target_scope_checked===false&&t.deduplication.no_other_selected_target_launch_active===false&&t.deduplication.no_observed_selected_target_acceptance===false);
 check("all_old_history_events_retained",eq(history.events.slice(0,-3),JSON.parse(base("PRESERVED_HISTORY.json")).events));
 check("all_old_activation_history_retained",eq(t.prior_accounting.historical_evidence.slice(0,-3),oldTemplate.prior_accounting.historical_evidence));
 check("223_whole_cost_once",history.events.at(-3).actual_added_seconds==="35.858915028"&&a223.cost.actual_whole_wrapper_seconds==="35.858915028"&&history.events.at(-3).already_counted_once===true);
 const rootLedger=get("reference/ROOT_ACCOUNTING_CLOSED226_225.json");
 const lateEvents=rootLedger.historical_evidence.filter(x=>["actual_native225_accepted_component","actual_native226_accepted_component"].includes(x.kind));
 check("late225_226_full_event_rows_exact",lateEvents.length===2&&eq(history.events.slice(-2),lateEvents)&&eq(t.prior_accounting.historical_evidence.slice(-2),lateEvents));
 check("Root_current_ledger_whole_pin",p(files["reference/ROOT_ACCOUNTING_CLOSED226_225.json"]).git_blob_sha1==="fb1225e87ac233e6864f4703be3de444ca77b59d");
 check("closed225_admission_whole_pin",p(files["reference/closed225/ROOT_COMPONENT_ADMISSION.json"]).git_blob_sha1==="c36562935fcb48f4f602fc15025a8d644e00e985");
 check("closed226_admission_whole_pin",p(files["reference/closed226/ROOT_COMPONENT_ADMISSION.json"]).git_blob_sha1==="d44bd62771e7967025fbb2f6bddfae9ad4e7dc07");
 check("late225_and226_actual_charges",get("reference/closed225/ROOT_COMPONENT_ADMISSION.json").cost.actual_whole_wrapper_seconds==="25.799398720"&&get("reference/closed226/ROOT_COMPONENT_ADMISSION.json").cost.actual_whole_wrapper_seconds==="18.644550882");
 const scale=13,toFixedInteger=s=>{const [a,b=""]=s.split(".");return BigInt(a)*10n**BigInt(scale)+BigInt(b.padEnd(scale,"0"));};
 check("exact_current_lower_arithmetic",toFixedInteger("5508.8610581419926")+toFixedInteger("25.799398720")+toFixedInteger("18.644550882")===toFixedInteger("5553.3050077439926"));
 check("current_closed_lower_bound",accounting.known_lower_bound_seconds==="5553.3050077439926"&&rootLedger.all_column50_known_lower_bound_seconds===accounting.known_lower_bound_seconds&&eq(input.accounting,accounting)&&eq(t.latest_root_accounting_observation,accounting));
 check("exact_total_null_unknown70705",accounting.exact_total_seconds===null&&accounting.old70705==="INTERRUPTED_UNKNOWN"&&accounting.unknown_remainder==="UNQUANTIFIED"&&t.prior_accounting.all_column50_seconds===null);
 check("no_fabricated_fresh_ledger",accounting.fresh_activation_ledger===null&&t.prior_accounting.all_column50_known_lower_bound_seconds===null&&input.authority.operative_ledger===null);
 check("later_costs_mandatory",accounting.subsequent_native_receipts_must_be_bound_by_Root===true&&accounting.later_outcomes_not_inferred===true);
 check("accepted223_only_control_baseline",input.reused_control_baseline.provider223_selected===false&&input.provider_selection.baseline223_object_selected===false);
 check("source_review_not_control_selfapproval",input.reused_source_peer.source_review_rerun===0&&input.authority.current_control_review===null&&input.reused_source_peer.reviewer==="/root/cap_continuation");
 return {schema:"p196-sole228-current-author-data-v1",scope:"Current disabled adapter only; no source proof or old control suite replay",checks:out,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,execution:{native:0,controller:0,helper:0,source_suite:0,old_suite:0,environment_probe:0,provider_compile:0,provider_replay:0,ref_mutation:0}};
}
