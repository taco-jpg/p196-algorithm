"use strict";
function verifyCaseTimeoutContextRepair(files,H){
 const records=[];
 const check=(name,pass,details=null)=>records.push({name,pass:!!pass,details});
 const json=p=>JSON.parse(files[p]);
 const eq=(a,b)=>H.canon(a)===H.canon(b);
 const fp=s=>H.fingerprint(s);
 const recipe=json("DATA_INPUT_RECIPE.json");
 for(const row of recipe.files){
  const body=files[row.path];
  check("whole:"+row.path,typeof body==="string"&&eq(fp(body),row.identity));
 }
 const delta=json("SOURCE_DELTA.json"),types=json("PUBLIC_TYPES.json"),
 scope=json("SOURCE_SCOPE.json"),reuse=json("IMMUTABLE_REUSE_BINDINGS.json");
 const source=files[types.source.file],audit=files[types.audit.file];
 const old=files["prior_source/"+types.source.file],
 oldAudit=files["prior_source/"+types.audit.file],oldTypes=json("prior_source/PUBLIC_TYPES.json");
 check("current_source_exact",eq(fp(source),Object.fromEntries(Object.entries(types.source).filter(([k])=>k!=="file"))));
 check("prior_source_exact",eq(fp(old),delta.original_candidate.source));
 check("current_audit_unchanged",audit===oldAudit&&eq(fp(audit),delta.original_candidate.audit));
 check("four_unique_groups",delta.groups.length===4&&new Set(delta.groups.map(g=>g.id)).size===4);
 let forward=old;
 for(const g of delta.groups){
  check("unique_forward:"+g.id,forward.split(g.before).length===2);
  check("before_pin:"+g.id,eq(fp(g.before),g.before_identity));
  check("after_pin:"+g.id,eq(fp(g.after),g.after_identity));
  forward=forward.replace(g.before,g.after);
 }
 check("entire_source_forward",forward===source);
 let inverse=source;
 for(const g of [...delta.groups].reverse()){
  check("unique_inverse:"+g.id,inverse.split(g.after).length===2);
  inverse=inverse.replace(g.after,g.before);
 }
 check("entire_source_inverse",inverse===old);
 const changedTypes=JSON.parse(JSON.stringify(types));
 changedTypes.source=oldTypes.source;
 check("only_source_pin_in_public_types",eq(changedTypes,oldTypes));
 check("full_boundary",types.original_binders===17&&types.original_premises===14&&types.conclusion_implications===5);
 check("literal_full_types_retained",types.complete_source_type===oldTypes.complete_source_type&&types.complete_literal_audit_type===oldTypes.complete_literal_audit_type);
 check("literal_audit_type_present",audit.includes(types.complete_literal_audit_type));
 check("no_public_premises_added",eq(scope.original_boundary.additional_public_premises,[])&&eq(delta.scope.new_public_premises,[]));
 function decls(s){
  const a=[...s.matchAll(/^(private\s+)?(theorem|lemma|def|abbrev|structure)\s+([^\s(:]+)/gm)];
  return a.map((m,i)=>{const w=s.slice(m.index,a[i+1]?.index??s.length),k=w.indexOf(":=");
   return {name:m[3],private:!!m[1],kind:m[2],offset:m.index,header:w.slice(0,k),body:w.slice(k),whole:w};});
 }
 const od=decls(old),cd=decls(source),db=json("DECLARATION_BINDINGS.json");
 check("all_44_declarations",od.length===44&&cd.length===44&&db.rows.length===44);
 let changed=0;
 for(let i=0;i<cd.length;i++){
  const a=od[i],b=cd[i],r=db.rows[i];
  check("declaration_name:"+b.name,a.name===b.name&&b.name===r.name);
  check("complete_header:"+b.name,a.header===b.header&&eq(fp(b.header),r.header));
  check("original_body:"+b.name,eq(fp(a.body),r.old_body));
  check("current_body:"+b.name,eq(fp(b.body),r.current_body));
  check("declared_body_change:"+b.name,(a.body!==b.body)===r.body_changed);
  if(a.body!==b.body)changed++;
 }
 check("only_two_body_changes",changed===2&&db.rows.filter(r=>r.body_changed).map(r=>r.name).join("|")==="actual_grand_three_frame|"+types.endpoint.split(".").at(-1));
 const pub=cd.find(d=>d.name===types.endpoint.split(".").at(-1));
 check("complete_public_source_type",pub.header.includes(types.complete_source_type));
 check("all_imports_options_namespace_prefix_exact",old.slice(0,od[0].offset)===source.slice(0,cd[0].offset));
 const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"];
 for(const option of options)check("unchanged_option:"+option,old.includes(option)&&source.includes(option)&&source.split(option).length===2);
 check("no_axiom_or_admit_introduced",!/\b(?:sorry|admit|axiom)\b/.test(delta.groups.map(g=>g.after).join("\n")));
 const last=json("REMOVED_IDENTIFIER_LAST_USES.json");
 check("seven_removed_proof_identifiers",last.rows.length===7);
 for(const row of last.rows){
  const g=delta.groups.find(g=>g.id===row.clear_group),
   at=old.indexOf(g.before)+g.before.length,
   re=new RegExp("\\b"+row.name+"\\b","g"),
   hits=[...old.slice(0,at).matchAll(re)];
  check("last_use_identity:"+row.name,hits.length>0&&hits.at(-1).index===row.last_original_offset);
  check("no_later_old_use:"+row.name,!new RegExp("\\b"+row.name+"\\b").test(old.slice(at))&&row.later_occurrences===0);
  const afterAt=source.indexOf(g.after)+g.after.length;
  check("no_later_current_use:"+row.name,!new RegExp("\\b"+row.name+"\\b").test(source.slice(afterAt)));
 }
 const aggregate=delta.groups.find(g=>g.id==="drop_projected_ancestor_aggregates");
 const pair=delta.groups.find(g=>g.id==="drop_used_same_history_plateau_aggregates");
 check("old_first_conjunct_preserved",source.indexOf("refine ⟨hOld, ?_⟩")<source.indexOf(aggregate.after)&&source.includes("  have hEighteen := hOld.2 hUten hU14 hU15\n  clear hFifth hBase hSev hOld\n"));
 check("same_witness_call_before_clear",pair.after.startsWith(pair.before.split("\n")[0]+"\n  clear hTwo hThird\n"));
 check("same_witness_call_arguments_exact",pair.before.split("\n")[0]===pair.after.split("\n")[0]);
 const width=delta.groups.find(g=>g.id==="private_width_successor_term");
 check("width_exact_successor_term",width.after==="      have hW16 : 16 ≤ W := by\n        rw [hWV]\n        exact Nat.succ_le_succ hV15\n");
 const frame=cd.find(d=>d.name==="actual_grand_three_frame");
 check("width_suppliers_in_same_frame",frame.whole.includes("have hV15 : 15 ≤ V")&&frame.header.includes("W = V + 1")&&frame.whole.includes("hVeight, hWV, hLW"));
 check("public_48_omega_calls_retained",(pub.body.match(/\bomega\b/g)||[]).length===48);
 check("private_width_omega_removed",(frame.body.match(/\bomega\b/g)||[]).length===0);
 check("new_clear_count",delta.groups.filter(g=>/\n\s+clear /.test(g.after)).length===3);
 const priorReview=json("prior_review/INDEPENDENT_SOURCE_REVIEW.json"),priorBindings=json("prior_review/REVIEW_INPUT_BINDINGS.json"),root=json("prior_root_authentication/ROOT_SOURCE_AUTHENTICATION.json");
 check("genuine_prior_scope_only",priorReview.status==="PASS_UNCOMPILED"&&priorReview.candidate.commit===delta.original_candidate.commit&&priorReview.native_acceptance===null&&priorReview.new_object===null);
 check("prior_review_exact_source_audit",priorReview.source.sha256===fp(old).sha256&&priorReview.audit.sha256===fp(audit).sha256);
 check("prior_review_full_types",priorReview.complete_source_type===types.complete_source_type&&priorReview.complete_literal_audit_type===types.complete_literal_audit_type);
 check("prior_review_boundary",priorReview.original_binders===17&&priorReview.original_premises===14&&priorReview.original_conclusion_implications===5&&eq(priorReview.additional_public_premises,[]));
 check("prior_bindings_join",priorBindings.candidate.commit===delta.original_candidate.commit&&priorBindings.candidate.packet_tree===reuse.grafts.find(g=>g.prefix==="prior_source").packet_tree);
 check("prior_root_not_current_repair_approval",root.native_acceptance===null&&root.compiled===false&&root.approved_for_native===false&&scope.current_native_object===null&&scope.current_source_approval===null);
 const failure=json("original_failure/FAILURE_ASSESSMENT.json"),
 run=json("original_failure/original/r64-eighteenth-case-exclusion-native/evidence/run.json"),
 stage=run.stages[0];
 check("actual_failed_head",run.source_commit==="d115e80eb59ea19bcaf54b9acd0de6490143a257"&&failure.head===run.source_commit);
 check("actual_identifiers",failure.run===52072942298&&failure.job===161011695880&&failure.attempt===1);
 check("actual_single_timeout",run.status==="failed"&&run.stages.length===1&&stage.stage==="compile"&&stage.returncode===124&&stage.timeout===true&&stage.seconds===1200.0193989709999);
 check("actual_empty_compile_log",files["original_failure/original/r64-eighteenth-case-exclusion-native/evidence/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.compile.log"]===""&&stage.log_sha256===fp("").sha256);
 check("actual_source_exact_old",files["original_failure/original/r64-eighteenth-case-exclusion-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean"]===old);
 check("actual_audit_exact",files["original_failure/original/r64-eighteenth-case-exclusion-native/lean/Audits/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean"]===audit);
 check("no_native_acceptance",run.targets.length===0&&Object.keys(stage.postcheck.new_object_hashes).length===0&&failure.native_acceptance===false&&failure.new_object===null&&failure.successful_replay===null&&failure.imported_audit===null);
 check("original_inputs_and_runtime_preserved",stage.postcheck.status==="passed"&&stage.postcheck.accepted_import_count===59&&stage.postcheck.actual_link_count===59&&stage.postcheck.restored_objects.count===59&&stage.postcheck.runtime.status==="passed"&&stage.postcheck.runtime.actual_entries===5151&&stage.postcheck.failures.length===0&&stage.postcheck.mode_failures.length===0);
 check("no_prior_reexecution",run.old_source_compilations===0&&run.old_replays===0&&run.canonical_key_updates===0&&run.canonical_activation===false&&run.version_probes===0);
 check("unchanged_native_stage_bound",run.native_processes_started===1&&run.native_launch_attempts===1);
 const manifest=json("accepted_context/accepted_imports.json"),closure=json("accepted_context/EXACT_SOURCE_CLOSURE.json");
 check("exact_59_accepted_records",manifest.imports.length===59&&new Set(manifest.imports.map(r=>r.module)).size===59);
 for(const r of manifest.imports){
  const path=r.module.replace(/\./g,"/")+".olean";
  check("original_object_snapshot:"+r.module,run.accepted_import_snapshot[path]===r.object.sha256);
  check("accepted_graph:"+r.module,eq(closure.accepted_graph[r.module],r.imports));
 }
 check("source_graph_60_97_5",Object.keys(closure.graph).length===60&&closure.total_nodes===60&&closure.project_edges===97&&closure.standard_edges===5&&eq(run.source_graph,closure.graph));
 const imported=[...source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
 check("one_same_accepted_supplier",imported.length===1&&eq(closure.target_graph[types.module],imported)&&manifest.imports.some(r=>r.module===imported[0]));
 const admission=json("accepted_context/eighteenth_admission/ROOT_NATIVE_ACCEPTANCE.json");
 check("real_current_eighteenth_admission",admission.native_acceptance===true&&manifest.imports.find(r=>r.module===imported[0]).object.sha256===admission.new_object.sha256);
 const boundary=json("prior_native/NATIVE_BOUNDARY.json");
 check("native_boundary_retained",boundary.scope.accepted_inputs===59&&boundary.scope.new_modules===1&&boundary.scope.new_endpoints===1&&boundary.scope.native_stages===3&&boundary.process_cap===3&&boundary.accepted_proof_compilation===0&&boundary.accepted_replay===0);
 check("native_unit_unchanged",boundary.unchanged_native_unit.bytes===3921&&boundary.unchanged_native_unit.sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 check("strict_native_policy_retained",boundary.strict_warnings===true&&boundary.canonical_activation===false&&boundary.version_probes===0);
 for(const g of reuse.grafts){
  check("exact_graft_tree:"+g.prefix,H.buildGitTree(g.rows,H).sha===g.packet_tree&&g.rows.length===g.file_count);
  check("unique_graft_paths:"+g.prefix,new Set(g.rows.map(r=>r.path)).size===g.rows.length);
 }
 for(const a of reuse.aliases)check("exact_context_alias:"+a.path,eq(fp(files[a.path]),a.pin));
 const cost=json("COST_DIAGNOSIS.json"),role=json("AUTHOR_ROLE_AND_EXECUTION_BOUNDARY.json");
 check("no_measured_hotspot_claim",cost.diagnosis.measured_hotspot===null&&cost.diagnosis.performance_improvement_measured===false&&scope.hotspot_identified===false&&scope.performance_improvement_measured===false);
 check("source_only_boundaries",role.current_native_processes===0&&role.original_provider_requests===0&&role.model_processes===0&&role.controller_or_helper_executions===0&&role.reference_mutations===0);
 check("parked_successors_stay_blocked",scope.dependent_preparations.twentieth60==="BLOCKED_UNCHANGED"&&scope.dependent_preparations.twentieth_nine61==="BLOCKED_UNCHANGED");
 const failed=records.filter(r=>!r.pass);
 return {schema:1,status:failed.length?"FAIL":"PASS_SOURCE_DATA_UNCOMPILED",check_count:records.length,failed:failed.length,
 source:fp(source),audit:fp(audit),scope:{accepted_inputs:59,new_modules:1,endpoints:1,original_binders:17,original_premises:14,conclusion_implications:5},records};
}
