
function check238r2Scope(F,O,refs,fingerprint){
 const checks=[],add=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinEq=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 const parse=p=>JSON.parse(F[p]),old=p=>JSON.parse(O[p]);
 const I=parse("INPUT_BINDINGS.json"),T=parse("ACTIVATION.TEMPLATE.json"),S=parse("CURRENT_SOURCE_AUTHORITY.json"),B=parse("BASELINE_ACTUAL_CONTROL_BINDINGS.json"),Q=parse("QUERY_INVENTORY.json"),G=parse("SOURCE_IMPORT_CLOSURE.json"),A=parse("CURRENT_PREPARATION_ACCOUNTING.json"),C=parse("CURRENT_CONTROL_REVIEW.REQUIRED.json"),K=parse("CLOSED_ORIGINAL238R1_FAILURE.json");
 const runner=F["HOSTED_RUNNER.py"],workflow=F["HOSTED_WORKFLOW.yml.txt"];
 const targetLine=runner.split("\n").find(x=>x.startsWith("TARGETS = ")),targets=JSON.parse(targetLine.slice("TARGETS = ".length)),target=targets[0];
 const oldTarget=JSON.parse(O["HOSTED_RUNNER.py"].split("\n").find(x=>x.startsWith("TARGETS = ")).slice("TARGETS = ".length))[0];
 add("target.sole",targets.length===1&&target.module==="OneEightLow111TwelveMiddleSuccessor",targets.map(x=>x.module));
 add("target.valid_python_json_subset",!/\b(?:null|true|false)\b/.test(targetLine),true);
 add("target.input_equal",eq(I.ordered_targets,targets),1);
 add("target.current_source",eq(target.source_pin,[refs.source.pin.bytes,refs.source.pin.sha256])&&target.source_git_sha1===refs.source.pin.git_blob_sha1,refs.source.pin);
 add("target.full_audit",eq(target.audit_pin,[refs.audit.pin.bytes,refs.audit.pin.sha256])&&target.audit_git_sha1===refs.audit.pin.git_blob_sha1,refs.audit.pin);
 const allowed=["source_origin_handoff","source_review_blob","source_review_scope","source_pin","source_git_sha1","source_review_publication_status","source_review_publication","source_review_path","prior_repair01_source_review_blob","prior_repair01_source_review_publication"];
 const changed=[...new Set([...Object.keys(target),...Object.keys(oldTarget)])].filter(k=>!eq(target[k],oldTarget[k]));
 add("target.changed_fields_bounded",changed.every(k=>allowed.includes(k))&&changed.length===allowed.length,changed);
 for(const role of ["source","audit"]){
  add("query."+role+".current_inventory",eq(target[role+"_commands"],Q[role+"_commands"])&&eq(target[role+"_queries"],Q[role+"_queries"]),4);
  add("query."+role+".unchanged",eq(target[role+"_commands"],oldTarget[role+"_commands"])&&eq(target[role+"_queries"],oldTarget[role+"_queries"]),4);
  add("query."+role+".whole_source_commands",eq(refs[role].text.split("\n").filter(s=>/^#(?:check|print axioms)\b/.test(s)),target[role+"_commands"]),target[role+"_commands"]);
  add("query."+role+".paired_order",target[role+"_queries"].length===4&&target[role+"_queries"].every((q,j)=>q[0]===(j%2?"axioms":"check")),target[role+"_queries"]);
 }
 add("query.full18_17",Q.literal_declarations===2&&target.literal_declarations===2&&eq(Q.public_arities,[18,17])&&eq(Q.full_literal_arities,[18,17]),[18,17]);
 add("query.total8",Q.ordered_outputs===8,8);
 add("query.allowed_axioms",eq(Q.allowed_axioms,["propext","Classical.choice","Quot.sound"]),Q.allowed_axioms);
 add("source.peer_matches_Root",pinEq(S.current.main,refs.source_peer.pin)&&target.source_review_blob===refs.source_peer.pin.git_blob_sha1,refs.source_peer.pin);
 const sp=JSON.parse(refs.source_peer.text);
 add("source.reviewed_pair",pinEq(sp.source,refs.source.pin)&&pinEq(sp.full_audit,refs.audit.pin)&&pinEq(S.source,sp.source)&&pinEq(S.full_literal_audit,sp.full_audit),true);
 add("source.final49_8",S.current.comparisons===49&&S.current.assessments===8&&S.current.source_only===true&&S.native_admission===false,{comparisons:49,assessments:8});
 add("source.publication",S.current.publication===refs.source_peer.origin.commit&&S.current.path===refs.source_peer.origin.path&&target.source_review_publication===S.current.publication,S.current.publication);
 add("source.no_caller_change_credit",sp.new_caller_hypotheses===0&&sp.full_audit_unchanged===true&&S.old_source_or_author_suites_repeated===0,true);
 add("source.current_roles",S.source_author==="/root/cap_continuation"&&S.control_author==="/root/cap_continuation"&&S.independent_source_reviewer==="/root",true);
 const OI=old("INPUT_BINDINGS.json"),OT=old("ACTIVATION.TEMPLATE.json"),OG=old("SOURCE_IMPORT_CLOSURE.json");
 add("providers.selection_exact",eq(I.provider_selection,OI.provider_selection),36);
 for(const p of ["identity52","closed36","standard_library"])add("providers.pin."+p,eq(I.pins[p],OI.pins[p]),I.pins[p]);
 for(const p of ["topological_order","accepted_imports","original_selected","selected_total","total_object_bytes","encoded_parts"])add("providers.graph."+p,eq(G[p],OG[p]),typeof G[p]==="object"?"UNCHANGED":G[p]);
 add("providers.only228",eq(target.source_imports,["OneEightLow111SmallSurvivorSuccessor"])&&eq(G.direct_imports,target.source_imports),G.direct_imports);
 for(const [k,v]of Object.entries({historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}))add("counts."+k,I.count_joins[k]===v,v);
 const gates=[
  'require(len(recorded) == 52 and len({row["module"] for row in recorded}) == 52,',
  'require(len(SELECTED_PROVIDERS) == 36 and len(set(SELECTED_PROVIDERS)) == 36 and',
  'require(len(carriers) == 36 and len({row["module"] for row in carriers}) == 36 and',
  'require(len(self.provider_paths) == 36, "Selected accepted providers did not all restore")',
  'len(self.report["restored_accepted_objects"]) == 36)',
  'return len(admitted) == 1'
 ];
 gates.forEach((g,j)=>add("counts.executable"+(j+1),runner.includes(g),g));
 add("counts.parts_raw",G.encoded_parts===72&&G.total_object_bytes===81937768&&I.provider_selection.encoded_parts===72&&I.provider_selection.total_object_bytes===81937768,{parts:72,raw:81937768});
 add("providers.no_native",T.provider_restoration.accepted_modules===36&&T.provider_restoration.provider_compile_count===0&&T.provider_restoration.provider_replay_count===0,T.provider_restoration);

 for(const k of ["resources","runner_budget_seconds","final_reserve_seconds","job_minutes","step_minutes","runtime","shared_failure_hook","approved_public_evidence_helper","bootstrap_retry_qualification"])add("protected."+k,eq(I[k],OI[k]),typeof I[k]==="object"?"UNCHANGED":I[k]);
 add("protected.template_limits",eq(T.limits,OT.limits)&&T.runner_budget_seconds===750,T.limits);
 add("protected.workflow_outer",workflow.includes("timeout-minutes: 14")&&workflow.includes("timeout-minutes: 13"),[14,13]);
 add("protected.full_native_engine",runner.includes('"compile"')&&runner.includes('"default_replay"')&&runner.includes('"full_literal_audit"')&&!runner.includes("DECLARATION_PROGRESS.jsonl"),true);
 add("authority.disabled",T.enabled===false&&T.maximum_new_targets===1,T.status);
 for(const k of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"])add("authority.template_null."+k,T[k]===null,null);
 for(const k of ["task","grant","activation_id","current_control_review","operative_ledger"])add("authority.inputs_null."+k,I.authority[k]===null,null);
 for(const k of ["prior_consumed_seconds","all_column50_seconds","all_column50_known_lower_bound_seconds"])add("authority.ledger_null."+k,T.prior_accounting[k]===null,null);
 add("authority.797",runner.includes('task["owner"] == "bowen" and task["agentNumber"] == 797')&&I.required_actual_actor.owner==="bowen"&&I.required_actual_actor.agentNumber===797,I.required_actual_actor);
 add("authority.task_fence_expiry",runner.includes('task["taskId"]')&&runner.includes('task["fence"]')&&runner.includes('task["expiresAt"]'),true);
 add("authority.current_reviewer",C.designated_independent_reviewer==="/root/audit_existing"&&C.current_independent_control_peer===null&&C.source_peer_is_not_controls_review===true,C.designated_independent_reviewer);
 add("authority.peer_alias",workflow.includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")')&&C.required_workflow_review_path==="CURRENT_CONTROL_REVIEW.json",C.required_workflow_review_path);
 add("authority.unique_scope",I.scope_id==="238r2"&&T.scope_id==="238r2"&&I.proposed_root.endsWith("238-repair02")&&I.proposed_workflow.endsWith("repair02-core.yml"),I.proposed_root);
 add("authority.source_not_controls",I.authority.explicit_source_review_blocker===false&&I.authority.current_control_review===null&&S.current_control_review===null,true);
 add("scope.success",runner.includes('"PASS_TWELVE_MIDDLE_SUCCESSOR_REPAIR02_CORE"')&&!runner.includes('"PASS_TWELVE_MIDDLE_SUCCESSOR_REPAIR01_CORE"'),true);
 add("scope.template_executable_pins",T.approved_runner_sha256===fingerprint(runner).sha256&&T.approved_workflow_sha256===fingerprint(workflow).sha256,true);
 add("scope.runner_pin_twice",workflow.split(fingerprint(runner).sha256).length-1===2,2);
 add("baseline.actual_runner_workflow",pinEq(B.runner,refs.actual_runner.pin)&&pinEq(B.workflow,refs.actual_workflow.pin),true);
 add("baseline.consumed_activation",pinEq(B.consumed_activation,refs.actual_activation.pin)&&B.activation_reused===false,refs.actual_activation.pin);
 add("baseline.prior1125_16",pinEq(B.genuine_prior_control_peer,refs.actual_prior_peer.pin)&&B.comparisons===1125&&B.assessments===16&&B.old_suites_repeated===0,true);
 for(const [key,ref]of [["raw_log","failure_log"],["public_receipt","failure_receipt"],["root_intake","failure_intake"],["unique_cost","failure_cost"]])add("failure.binding."+key,pinEq(K[key],refs[ref].pin),refs[ref].pin);
 add("failure.actual_identity",K.run_id===52591169876&&K.job_id===162732785661&&K.head==="90501beeab0702a211afa0b629094c1ea2caf885",K.head);
 add("failure.zero_admission",K.compile_returncode===1&&K.stage_count===1&&K.replay==="UNRUN"&&K.audit==="UNRUN"&&K.admitted_objects===0,true);
 add("failure.full_cost_once",K.whole_seconds==="46.200091058"&&K.counted_once===true&&K.added_again===false&&K.leaf_included_not_added==="21.961590794"&&K.data_transport_seconds_separate==="3.330647832",true);
 add("failure.opaque",K.raw_receipt_opaque===true&&A.raw_receipts_opaque===true,true);
 add("failure.ready_before_activation",I.authority.complete_original238r1_failure_bound===true&&pinEq(C.complete_original_failure_bound,fingerprint(F["CLOSED_ORIGINAL238R1_FAILURE.json"])),true);
 add("accounting.history_prefix_exact",eq(T.prior_accounting.historical_evidence.slice(0,-1),OT.prior_accounting.historical_evidence),OT.prior_accounting.historical_evidence.length);
 add("accounting.no_double_charge",T.prior_accounting.historical_evidence.at(-1).new_charge_added===false&&A.original238r1.added_again===false,true);
 add("accounting.observation_only",A.known_lower_bound_seconds==="9283.3400210959926"&&A.current_operative_ledger===null&&A.all_later_Root_events_require_fresh_binding===true,A.known_lower_bound_seconds);
 add("accounting.unknown_permanent",A.exact_total_seconds===null&&A.old70705==="INTERRUPTED_UNKNOWN"&&A.unknown_remainder==="UNQUANTIFIED",true);
 return {schema:"p196-238repair02-independent-current-scope-review-v1",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),old_suite_rerun:false,source_suite_rerun:false,native:0,provider:0,ref_mutation:0};
}
