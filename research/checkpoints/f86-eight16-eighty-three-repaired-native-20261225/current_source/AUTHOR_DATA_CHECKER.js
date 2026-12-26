function verifyEight83RepairData(input, H) {
  const files=input.files, checks=[];
  const check=(name,ok,detail)=>checks.push({name,passed:!!ok,...(detail===undefined?{}:{detail})});
  const parse=p=>JSON.parse(files[p]);
  const source=files["draft/OuterElevenTenEightSixteenEightyThreeSupport.lean.txt"];
  const audit=files["draft/FullTypeAudit.lean.txt"];
  const original=files["history/ORIGINAL_SOURCE.lean.txt"];
  const delta=parse("SOURCE_DELTA.json"),types=parse("PUBLIC_TYPES.json");
  const prior=parse("history/CURRENT_PRIOR_SOURCE_REVIEW.json");
  const oldPrior=parse("history/INITIAL_SOURCE_REVIEW.json");
  const run=parse("history/ORIGINAL_RUN.json");
  const log=files["history/ORIGINAL_COMPILE.log"];
  const fpEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;
  check("source_exact_identity",fpEq(H.fingerprint(source),types.source));
  check("audit_exact_identity",fpEq(H.fingerprint(audit),types.audit));
  check("failed_original_source_identity",fpEq(H.fingerprint(original),delta.original));
  check("current_prior_review_binds_failed_source",fpEq(H.fingerprint(original),prior.source));
  check("current_prior_review_preserved_status",prior.status==="PASS_UNCOMPILED");
  check("current_prior_review_preventive_history",prior.classification==="STATIC_ONLY_PREVENTIVE_REPAIR");
  check("historical_prior_review_distinct_source",oldPrior.source.sha256!==prior.source.sha256);
  check("all_prior_audits_exact",prior.audit.sha256===types.audit.sha256&&oldPrior.audit.sha256===types.audit.sha256);
  check("literal_audit_original_exact",audit===files["history/ORIGINAL_FULL_AUDIT.lean.txt"]);
  check("five_inverse_groups",delta.groups.length===5);
  let forward=original;
  for(const g of delta.groups){
    check("unique_original_span:"+g.id,forward.split(g.before).length===2);
    check("before_span_identity:"+g.id,fpEq(H.fingerprint(g.before),g.before_identity));
    check("after_span_identity:"+g.id,fpEq(H.fingerprint(g.after),g.after_identity));
    forward=forward.replace(g.before,g.after);
  }
  check("exact_forward",forward===source);
  let inverse=source;
  for(const g of [...delta.groups].reverse()){
    check("unique_repair_span:"+g.id,inverse.split(g.after).length===2);
    inverse=inverse.replace(g.after,g.before);
  }
  check("exact_inverse",inverse===original);
  function declarations(t){
    const ms=[...t.matchAll(/^(private )?(theorem|def|abbrev|structure) ([A-Za-z0-9_]+)/gm)];
    return ms.map((m,i)=>{const e=i+1<ms.length?ms[i+1].index:t.indexOf("\nend ",m.index);const stop=e<0?t.length:e;return {name:m[3],kind:m[2],header:t.slice(m.index,t.indexOf(":=",m.index)),body:t.slice(m.index,stop)};});
  }
  const before=declarations(original),after=declarations(source);
  const permitted=new Set(["incoming_p10_nine","grand_tenth_cases","grand_eleventh_cases","same_future_six_seven_bound","incoming_seventeen_eighteen_cut"]);
  check("declaration_count_43",before.length===43&&after.length===43);
  check("theorem_count_42",after.filter(x=>x.kind==="theorem").length===42);
  for(let i=0;i<before.length;i++){
    check("header_exact:"+before[i].name,before[i].header===after[i].header);
    check("body_delta_scope:"+before[i].name,(before[i].body!==after[i].body)===permitted.has(before[i].name));
  }
  check("support_definition_exact",before.find(x=>x.kind==="def").body===after.find(x=>x.kind==="def").body);
  const name=types.endpoint.split(".").pop(),mark="theorem "+name;
  check("whole_public_suffix_exact",original.slice(original.indexOf(mark))===source.slice(source.indexOf(mark)));
  const start=source.indexOf(mark)+mark.length;
  const ty=source.slice(start,source.indexOf(" := by",start));
  const auditStart=audit.indexOf("\nexample")+"\nexample".length;
  const lit=audit.slice(auditStart,audit.indexOf(" := by",auditStart));
  check("full_source_type_exact",ty===prior.complete_source_type&&ty===types.complete_source_type);
  check("full_literal_type_exact",lit===prior.complete_literal_audit_type&&lit===types.complete_literal_audit_type);
  check("public_telescope_exact",types.public_telescope===prior.public_telescope);
  check("original_17_14_five",types.original_binders===17&&types.original_premises===14&&types.conclusion_implications===5&&types.new_premises===0);
  const imports=t=>t.split("\n").filter(x=>/^import /.test(x));
  const options=t=>t.split("\n").filter(x=>/^set_option /.test(x));
  check("imports_exact",JSON.stringify(imports(source))===JSON.stringify(imports(original)));
  check("options_exact",JSON.stringify(options(source))===JSON.stringify(options(original)));
  check("no_forbidden_proof_tokens",!/\b(sorry|admit|axiom|native_decide|by_contra)\b/.test(source));
  check("current_source_only_one_public_endpoint",after.filter(x=>x.name.startsWith("actual196_")).length===1);
  check("new_proofs_explicit_actual_quotients",source.includes("have hk : (x + f) / 10 = 0")&&source.includes("have hk : (y + g) / 10 = 0"));
  check("literal_reflected_index_proof",source.includes("have he : carry B (N - 10) = (B 10 + carry B (N - 11)) / 10 :="));
  check("literal_ancestor_emission_proof",source.includes("have hAP12 : P 12 = (A 12 + carry A 12) % 10 +"));
  check("direct_positive_summand_join",source.includes("exact Nat.le_trans hDelayed (Nat.le_add_left _ _)"));
  const current=parse("EXACT_SOURCE_CLOSURE.json"),oldGraph=parse("authority/ORIGINAL_SOURCE_CLOSURE.json");
  check("closure_48_84_5",current.nodes.length===48&&current.project_edges.length===84&&current.standard_edges.length===5);
  check("closure_edges_unchanged",JSON.stringify(current.project_edges)===JSON.stringify(oldGraph.project_edges)&&JSON.stringify(current.standard_edges)===JSON.stringify(oldGraph.standard_edges));
  check("closure_graph_unchanged",JSON.stringify(current.graph)===JSON.stringify(oldGraph.graph));
  check("current_scope_46_plus_pending84_plus_target",current.accepted_inputs===46&&current.pending_inputs===1&&current.new_modules===1&&current.endpoints===1&&current.native_stages===3);
  check("single_current_target",current.ordered_targets.length===1&&current.ordered_targets[0]===types.module);
  const manifest=parse("authority/ORIGINAL_ACCEPTED46_MANIFEST.json");
  check("accepted46_records",manifest.records.length===0&&manifest.imports.length===46);
  check("accepted_manifest_matches_frozen_body",fpEq(H.fingerprint(files["authority/ORIGINAL_ACCEPTED46_MANIFEST.json"]),parse("DEPENDENCY_AND_REVIEW_STATUS.json").accepted_manifest));
  const scope=parse("DEPENDENCY_AND_REVIEW_STATUS.json");
  check("dependency84_pending_not_promoted",scope.dependency84.root_semantic_admission==="PENDING"&&scope.dependency84.object_provider_promotion===false);
  check("dependency84_must_not_repeat",scope.dependency84.must_not_recompile_or_replay===true);
  check("current_independent_review_pending",scope.current_independent_review.status==="PENDING"&&scope.current_independent_review.commit===null);
  check("current_execution_absent",scope.current_native_execution.status==="NOT_EXECUTED"&&scope.current_native_execution.object===null);
  check("original_run_head_exact",run.source_commit==="c91b2bf174768b4fe5cf09909d94503f256c9f6c");
  check("original_failed_status",run.status==="failed");
  check("four_original_stages",run.stages.length===4&&run.native_processes_started===4);
  check("first84_three_stages_passed",run.stages.slice(0,3).every(s=>s.status==="passed"&&s.returncode===0)&&run.stages.slice(0,3).map(s=>s.stage).join(",")==="compile,official_replay,imported_audit");
  check("Eight83_compile_only_failed",run.stages[3].module===types.module&&run.stages[3].stage==="compile"&&run.stages[3].returncode===1&&run.stages[3].status==="failed");
  check("only84_target_success",run.targets.length===1&&run.targets[0].module.endsWith("EightyFourSupport")&&run.targets[0].status==="passed");
  check("no83_object",!Object.keys(run.latest_postcheck.new_object_hashes).some(x=>x.includes("EightyThree")));
  check("original_no_old_proofs",run.old_source_compilations===0&&run.old_replays===0);
  check("actual_original_46_guard",run.latest_postcheck.status==="passed"&&run.latest_postcheck.accepted_import_count===46&&run.latest_postcheck.restored_objects.status==="passed");
  check("actual_original_runtime5151_guard",run.latest_postcheck.runtime.status==="passed"&&run.latest_postcheck.runtime.actual_entries===5151);
  check("compile_log_hash_matches_receipt",H.fingerprint(log).sha256===run.stages[3].log_sha256);
  const errorLines=[...new Set([...log.matchAll(/\.lean:(\d+):\d+: error:/g)].map(m=>+m[1]))];
  check("five_exact_observed_locations",JSON.stringify(errorLines)===JSON.stringify([338,350,356,398,706]));
  check("recovery_sorryAx_preserved_only_as_failure",log.includes("sorryAx")&&!source.includes("sorryAx"));
  const apis=parse("API_BINDINGS.json");
  for(const a of apis.new_standard_API_uses){
    const body=files[a.file];
    check("full_core_API_body:"+a.name,fpEq(H.fingerprint(body),a.provider));
    check("exact_core_API_header:"+a.name,body.includes(a.exact_header));
    check("pinned_core_API_version:"+a.name,a.provider_ref==="v4.19.0"&&a.provider_repository==="leanprover/lean4");
  }
  check("le_add_left_orientation",apis.new_standard_API_uses.find(x=>x.name==="Nat.le_add_left").exact_header==="theorem le_add_left (n m : Nat): n ≤ m + n ");
  check("div_eq_of_lt_type",apis.new_standard_API_uses.find(x=>x.name==="Nat.div_eq_of_lt").exact_header==="theorem div_eq_of_lt (h₀ : a < b) : a / b = 0 ");
  for(const row of input.authenticated_inputs){
    check("complete_input_identity:"+row.file,fpEq(H.fingerprint(files[row.file]),row));
  }
  const failed=checks.filter(c=>!c.passed);
  return {schema:1,status:failed.length?"FAILED":"PASS_AUTHOR_DATA_ONLY",check_count:checks.length,failed_count:failed.length,checks,limitations:["No Lean elaboration, kernel proof checking, model evaluation, or native execution is performed.","Checks of original run guards bind the preserved original receipt; they do not rehash unavailable original physical roots.","Author checks are not independent source approval or native admission."]};
}
