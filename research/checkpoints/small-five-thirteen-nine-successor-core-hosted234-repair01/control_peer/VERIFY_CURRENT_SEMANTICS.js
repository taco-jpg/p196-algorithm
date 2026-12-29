function review234CurrentSemantics(F, P, H) {
  const rows=[], ok=(id,condition,evidence)=>rows.push({id,pass:!!condition,...(evidence===undefined?{}:{evidence})});
  const same=(a,b)=>H.canon(a)===H.canon(b), J=p=>JSON.parse(F[p]);
  const pin=(path,expected)=>expected && ["bytes","sha256","git_blob_sha1"].every(k=>P[path][k]===expected[k]);
  const R=F["HOSTED_RUNNER.py"],W=F["HOSTED_WORKFLOW.yml.txt"],oldR=F["history/original234_packet/HOSTED_RUNNER.py"];
  const I=J("INPUT_BINDINGS.json"),T=J("ACTIVATION.TEMPLATE.json"),S=J("PREPARATION_SCOPE.json"),Q=J("QUERY_INVENTORY.json");
  const C=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),ID=J("ACCEPTED_OBJECT_IDENTITIES_52.json"),G=J("SOURCE_IMPORT_CLOSURE.json");
  const source="source/OneEightLow111FiveThirteenNineSuccessor.lean.txt",audit="source/OneEightLow111FiveThirteenNineSuccessorAudit.lean.txt";
  const target=JSON.parse(R.match(/^TARGETS = (.+)$/m)[1]),selected=JSON.parse(R.match(/^SELECTED_PROVIDERS = (.+)$/m)[1]);
  ok("target.sole_exact_module",target.length===1 && target[0].module==="OneEightLow111FiveThirteenNineSuccessor");
  const t=target[0],names=target.map(x=>x.module);
  ok("target.current_input_full_value",same(I.ordered_targets,target));
  ok("target.current_template_order",same(T.target_order,names)&&T.maximum_new_targets===1);
  ok("target.current_manifest_order",same(C.target_order,names));
  ok("target.current_scope",S.target===t.module&&S.working_label==="234repair01"&&S.other_targets.length===0);
  ok("target.source_three_pins",same(t.source_pin,[P[source].bytes,P[source].sha256])&&t.source_git_sha1===P[source].git_blob_sha1);
  ok("target.audit_three_pins",same(t.audit_pin,[P[audit].bytes,P[audit].sha256])&&t.audit_git_sha1===P[audit].git_blob_sha1);
  ok("target.source_current_repair_exact",P[source].git_blob_sha1==="f06cb9b650216937202ee01665349e9544f52d90");
  ok("target.audit_unchanged_exact",P[audit].git_blob_sha1==="b5f43db181900c69c02a05058c7baede445c9b95");
  ok("source.repair_peer_copy_exact",F[source]===F["reference/repair_source_peer/source/OneEightLow111FiveThirteenNineSuccessor.lean"]);
  ok("audit.repair_peer_copy_exact",F[audit]===F["reference/repair_source_peer/source/OneEightLow111FiveThirteenNineSuccessorAudit.lean"]);
  const peer=J("reference/repair_source_peer/INDEPENDENT_SOURCE_REVIEW.json"),join=J("reference/repair_source_peer/ROOT_PUBLICATION_JOIN.json");
  ok("source.authority_current_source_audit",pin(source,peer.candidate.source)&&pin(audit,peer.candidate.full_audit));
  ok("source.authority_current_focused_peer",t.source_review_blob===P["reference/repair_source_peer/INDEPENDENT_SOURCE_REVIEW.json"].git_blob_sha1&&peer.current_comparisons.count===61&&peer.current_assessments.count===9);
  ok("source.authority_publication",t.source_review_publication===join.publication&&join.publication==="24d5880e42a8f3d9a5bc35933e0d0130ab32bcf5");
  ok("source.authority_origin",t.source_origin_commit===join.source_publication&&t.source_repair_publication===peer.candidate.publication);
  ok("source.authority_descriptor",t.source_peer_descriptor===P["reference/repair_source_peer/PEER_COMPLETE.json"].git_blob_sha1);
  ok("source.authority_readback",t.source_peer_readback===P["reference/repair_source_peer/PEER_READBACK.json"].git_blob_sha1);
  ok("source.authority_delta",t.source_repair_delta===P["reference/repair_source_peer/PROOF_DELTA.json"].git_blob_sha1);
  ok("source.prior_whole_peer_preserved",t.original_source_review_blob===P["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"].git_blob_sha1&&peer.prior_source_authority.reexecuted===0);
  ok("source.original_exact_preimage",t.original_source_git_sha1===P["history/original234_packet/"+source].git_blob_sha1);
  for(const kind of ["source","audit"]) {
    const raw=F[kind==="source"?source:audit];
    const commands=raw.split(/\r?\n/).filter(l=>l.trimStart().startsWith("#"));
    const imports=[...raw.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
    const ns=raw.match(/^namespace\s+([A-Za-z0-9_.]+)\s*$/m)[1];
    const expected=commands.map(line=>line.startsWith("#check ")?["check",ns+"."+line.slice(7)]:["axioms",ns+"."+line.slice(14)]);
    ok("queries."+kind+".exact_order",same(commands,t[kind+"_commands"])&&same(commands,Q[kind+"_commands"]));
    ok("queries."+kind+".names_and_kinds",same(expected,t[kind+"_queries"])&&same(expected,Q[kind+"_queries"]));
    ok("queries."+kind+".exact_imports",same(imports,t[kind+"_imports"])&&same(imports,Q[kind+"_imports"]));
    ok("queries."+kind+".counts",commands.length===4&&expected.filter(x=>x[0]==="check").length===2&&expected.filter(x=>x[0]==="axioms").length===2);
  }
  ok("queries.complete_full_literals",t.literal_declarations===2&&Q.literal_declarations===2&&[...F[audit].matchAll(/^(?:theorem|example)\s+literal_[A-Za-z0-9_]+/gm)].length===2);
  ok("queries.contract_metadata",same(Q.public_arities,[18,17])&&same(Q.full_literal_arities,[18,17])&&same(S.public_arities,[18,17])&&same(S.full_literal_arities,[18,17]));
  ok("queries.allowed_axioms",same(Q.allowed_axioms,["propext","Classical.choice","Quot.sound"])&&R.includes('ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}'));
  ok("providers.six_count_joins",same(I.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
  ok("providers.actual_held_counts",ID.objects.length===52&&C.objects.length===36&&selected.length===36&&new Set(selected).size===36);
  ok("providers.scope_counts",same(S.counts,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36,encoded_parts:72,total_raw_bytes:81937768}));
  ok("providers.selected_order",same(selected,I.provider_selection.selected36)&&same(selected,G.topological_order)&&same(selected,C.objects.map(x=>x.module)));
  ok("providers.closed_manifest",C.complete===true&&C.unresolved.length===0&&C.activation_enabled===false);
  ok("providers.current_target_excluded",!selected.includes(t.module));
  ok("providers.minimum_direct_dependency",same(t.source_imports,["OneEightLow111SmallSurvivorSuccessor"])&&same(G.direct_imports,t.source_imports));
  ok("providers.all_graphs_equal",same(C.accepted_imports,G.accepted_imports)&&Object.keys(G.accepted_imports).length===36);
  const seen=new Set(),active=new Set(); let acyclic=true,closed=true;
  function walk(n) { if(n==="Std")return;if(active.has(n)){acyclic=false;return;}if(seen.has(n))return;if(!G.accepted_imports[n]){closed=false;return;}active.add(n);for(const dep of G.accepted_imports[n])walk(dep);active.delete(n);seen.add(n); }
  for(const dep of t.source_imports)walk(dep);
  ok("providers.exact_reachable_selection",acyclic&&closed&&same([...seen].sort(),[...selected].sort()));
  ok("providers.parts_and_bytes",C.objects.reduce((n,r)=>n+r.parts.length,0)===72&&C.objects.reduce((n,r)=>n+r.expected_object.bytes,0)===81937768);
  ok("providers.metadata_parts_and_bytes",G.encoded_parts===72&&G.total_object_bytes===81937768&&I.provider_selection.encoded_parts===72&&I.provider_selection.total_object_bytes===81937768);
  const identity=new Map(ID.objects.map(r=>[r.module,r]));
  for(const row of C.objects) {
    const old=identity.get(row.module);
    ok("providers.original_identity:"+row.module,!!old&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>row.expected_object[k]===old[k]));
  }
  const baselineMap=J("BASELINE234_COMPLETE_PATH_MAP.json");
  ok("history.original141_complete",baselineMap.entries.length===141&&new Set(baselineMap.entries.map(x=>x.path)).size===141);
  for(const row of baselineMap.entries) ok("history.original_exact:"+row.path,pin(row.current_carrier_path,row));
  const oldClosed=baselineMap.entries.find(r=>r.path==="CLOSED_ACCEPTED_OBJECT_MANIFEST.json");
  const oldIdentities=baselineMap.entries.find(r=>r.path==="ACCEPTED_OBJECT_IDENTITIES_52.json");
  ok("providers.complete_original_manifest_unchanged",pin("CLOSED_ACCEPTED_OBJECT_MANIFEST.json",oldClosed));
  ok("providers.complete_original_identities_unchanged",pin("ACCEPTED_OBJECT_IDENTITIES_52.json",oldIdentities));
  const oldI=J("history/original234_packet/INPUT_BINDINGS.json");
  ok("providers.input_selection_unchanged",same(I.provider_selection,oldI.provider_selection));
  ok("providers.restore_guard",R.includes('require(len(self.provider_paths) == 36, "Selected accepted providers did not all restore")'));
  ok("providers.final_guard",R.includes('len(self.report["restored_accepted_objects"]) == 36)'));
  ok("providers.activation_guard",R.includes('"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 36,'));
  const limits={memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1};
  ok("resources.exact_current",same(I.resources,limits)&&same(T.limits,limits)&&same(I.resources,oldI.resources));
  ok("resources.total_reserve",I.runner_budget_seconds===750&&I.final_reserve_seconds===30&&T.runner_budget_seconds===750&&R.includes("FINAL_RESERVE_NS = 30 * 10**9"));
  ok("resources.outer_limits",I.job_minutes===14&&I.step_minutes===13&&W.includes("timeout-minutes: 14")&&W.includes("timeout-minutes: 13"));
  ok("runtime.metadata_unchanged",same(I.runtime,oldI.runtime)&&I.runtime.standard_objects===1471&&I.runtime.native_runtime_records===5);
  function block(raw,start,end) { const s=raw.indexOf(start);if(s<0)throw new Error("Missing span "+start);const e=end?raw.indexOf(end,s+start.length):raw.length;if(e<0)throw new Error("Missing end "+end);return raw.slice(s,e); }
  for(const [label,start,end] of [
    ["manifest_and_query_parser","def validate_closed_manifest(","class Run:"],
    ["opening_resource_stage_restore","    def remaining(","    def execute("],
    ["native_three_stage_engine","    def execute(","    def finalize("],
    ["failure_and_public_export_helpers","def emit_leaf_failure_excerpt(","def main():"],
    ["guarded_main_and_cleanup","def main():",null]
  ]) ok("protected."+label,block(R,start,end)===block(oldR,start,end));
  ok("helper.approved_exact_definition",R.includes(F["PUBLIC_EVIDENCE_EXPORT.py"].trim())&&P["PUBLIC_EVIDENCE_EXPORT.py"].git_blob_sha1==="13b175237f43a0599a6207560144fa0b198273df");
  ok("helper.failure_excerpt_exact",R.includes(F["reference/SHARED_LEAF_FAILURE_EXCERPT.py"].trim())&&P["reference/SHARED_LEAF_FAILURE_EXCERPT.py"].git_blob_sha1==="accb9c193392ce15d807f16fe6f70cf7e31e1fa7");
  ok("workflow.runner_hash_twice",W.split(P["HOSTED_RUNNER.py"].sha256).length-1===2);
  ok("workflow.no_permissions",W.includes("permissions: {}")&&!W.includes("workflow_dispatch:"));
  ok("workflow.fixed_branch_and_activation_path",W.includes("      - p196-custody/f86-v163-recovery\n")&&W.includes("      - "+I.proposed_root+"/ACTIVATION.json\n"));
  ok("workflow.artifacts_always",W.includes("if: always()")&&W.includes("if-no-files-found: error")&&W.includes("compression-level: 0"));
  ok("workflow.target_root_consistency",I.proposed_root===S.root&&I.proposed_workflow===S.workflow&&R.includes('PACKET = "'+S.root+'"')&&W.includes('fetch("'+S.workflow+'"'));
  ok("template.runner_workflow_pin",T.approved_runner_sha256===P["HOSTED_RUNNER.py"].sha256&&T.approved_workflow_sha256===P["HOSTED_WORKFLOW.yml.txt"].sha256);
  ok("template.input_current_pin",pin("ACTIVATION.TEMPLATE.json",I.pins.activation_template));
  ok("template.closed_manifest_pin",same(T.closed_manifest_pin,[P["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"].bytes,P["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"].sha256]));
  ok("template.physical_standard_pins",T.physical_custody_sha256===P["ACCEPTED_OBJECT_IDENTITIES_52.json"].sha256&&T.standard_pins_sha256===P["STANDARD_LIBRARY_PINS.json"].sha256);
  ok("authority.template_disabled",T.enabled===false&&/^DISABLED_/.test(T.status));
  ok("authority.all_fresh_grants_unset",["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"].every(k=>T[k]===null)&&Object.values(I.authority).every(v=>v===null));
  ok("authority.797_not516",R.includes('task["owner"] == "bowen" and task["agentNumber"] == 797')&&!R.includes('task["agentNumber"] == 516')&&I.required_actual_actor.owner==="bowen"&&I.required_actual_actor.agentNumber===797);
  ok("authority.actor_fields_unset",["task","fence","expiresAt"].every(k=>I.required_actual_actor[k]===null));
  ok("authority.fresh_dedup_pending",T.deduplication.no_other_selected_target_launch_active===false&&T.deduplication.no_observed_selected_target_acceptance===false&&T.deduplication.selected_target_scope_checked===false);
  ok("authority.current_peer_required",J("CURRENT_CONTROL_REVIEW.REQUIRED.json").review===null&&J("CURRENT_CONTROL_REVIEW.REQUIRED.json").native_authority===false);
  const B=J("BASELINE_ACTUAL_CONTROL_BINDINGS.json"),oldReview=J("reference/original234/ROOT_CURRENT_CONTROL_REVIEW_RECOVERED.json");
  ok("baseline.failure_is_not_acceptance",B.original_admission===false&&B.original_full_receipt===null&&B.original_whole_cost===null&&B.native_run_id===52552285774&&B.native_head==="14a82e808154f7a4eefaf9bf84fc33e9ce554107");
  ok("baseline.whole_opaque_activation_bound",pin("reference/original234/ACTUAL_CONSUMED_ACTIVATION.json",B.actual_consumed_activation));
  ok("baseline.lost_detail_qualification",B.original_review_detail_rows_unpublished_and_lost===true&&B.original335_suite_repeated===false&&oldReview.runtime_recovery.original_detailed_comparison_rows_unpublished_and_lost===true);
  ok("baseline.no_old_review_reconstruction",oldReview.runtime_recovery.original_report_bytes_not_reconstructed===true&&oldReview.original_current_review_execution.comparisons===335);
  ok("baseline.input_template_joins",same(I.reused_control_baseline,B)&&same(T.executed_original234_baseline,B));
  const failure=J("ORIGINAL234_FAILURE_CUSTODY.json"),requirement=J("ORIGINAL234_COST_CLOSURE.REQUIRED.json"),A=J("CURRENT_PREPARATION_ACCOUNTING.json");
  ok("failure.original_receipt_and_cost_pending",requirement.full_original_receipt===null&&requirement.actual_raw_compile_log===null&&requirement.unique_whole_wrapper_cost===null&&requirement.Root_intake===null&&requirement.ledger_updated_once===false);
  ok("failure.activation_requires_closure",requirement.required_before_activation===true&&requirement.activation_authority===false&&same(T.required_original234_receipt_before_activation,requirement)&&same(I.original234_failure_requirement,requirement));
  ok("failure.exact_original_identity",requirement.original_run===52552285774&&requirement.original_job===162597471848&&requirement.original_head===B.native_head&&requirement.artifact_id===18157971155&&requirement.artifact_bytes===1474477&&requirement.artifact_sha256==="34245b93399000713941c417b0bc8e6ad74ea28e11e3ec56980f048c87f95b73");
  ok("failure.leaf_not_whole",requirement.failed_leaf_seconds_not_whole==="7.527931779"&&requirement.rendered_hook_is_not_raw_log===true&&failure.actual_raw_log===null&&failure.actual_raw_log_expected_bytes===2950&&failure.rendered_hook_log_bytes===2949&&failure.leaf_cost_added===false);
  ok("accounting.frozen_historical_observation",A.known_lower_bound_seconds==="6733.5973949069926"&&A.exact_total_seconds===null&&A.fresh_activation_ledger===null&&A.unknown_remainder==="UNQUANTIFIED");
  ok("accounting.input_template_observation_same",same(I.accounting,A)&&same(T.latest_root_accounting_observation,A));
  ok("accounting.operative_totals_unknown",T.prior_accounting.prior_consumed_seconds===null&&T.prior_accounting.all_column50_seconds===null&&T.prior_accounting.all_column50_known_lower_bound_seconds===null&&T.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN");
  ok("accounting.native_receipts_not_reserialized",A.raw_native_receipts_JS_parsed_or_reserialized===false);
  ok("execution.all_zero",Object.values(I.execution).every(v=>v===0)&&Object.values(S.execution).every(v=>v===0));
  return {schema:"p196-uniform-independent-234repair01-current-control-semantics-v1",rows,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,
    native_receipts_parsed:false,source_proof_suite_repeated:false,prior_control_suite_repeated:false};
}
