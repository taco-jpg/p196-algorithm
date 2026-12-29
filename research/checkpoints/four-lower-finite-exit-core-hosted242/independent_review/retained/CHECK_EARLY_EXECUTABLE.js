return function review242Early(H, b, inventory) {
  const rows = [];
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const add = (id,ok) => rows.push({id,pass:ok===true});
  const d = JSON.parse(b.executable_delta), inputs = JSON.parse(b.inputs), template = JSON.parse(b.template), peer=JSON.parse(b.baseline_peer);
  const targetLine=b.runner.split("\n").find(s=>s.startsWith("TARGETS = "));
  const targets=JSON.parse(targetLine.slice("TARGETS = ".length).replace('"source_review_path":None','"source_review_path":null'));
  const selected=JSON.parse(b.runner.split("\n").find(s=>s.startsWith("SELECTED_PROVIDERS = ")).slice("SELECTED_PROVIDERS = ".length));
  for (const [id,raw,pin] of [
    ["baseline_runner",b.baseline_runner,d.actual_baseline.runner],
    ["baseline_workflow",b.baseline_workflow,d.actual_baseline.workflow],
    ["current_runner",b.runner,d.current_runner],
    ["current_workflow",b.workflow,d.current_workflow],
    ["baseline_peer",b.baseline_peer,d.actual_baseline.genuine_control_peer]]) add(id+"_pin",eq(H.fingerprint(raw),pin));
  add("baseline_actual_identity",d.actual_baseline.actual_head==="c3a1296f32b3e46e105e0d8e99373977195bf211"&&d.actual_baseline.actual_run===52626873028&&d.actual_baseline.actual_job===162855103980);
  add("baseline_prior_genuine_scope",peer.focused_comparisons===95&&peer.assessments===13&&peer.reviewer==="/root"&&peer.author==="/root/audit_existing");
  add("baseline_peer_runner",peer.runner.git_blob_sha1===d.actual_baseline.runner.git_blob_sha1&&peer.runner.sha256===d.actual_baseline.runner.sha256);
  add("baseline_peer_workflow",peer.workflow.git_blob_sha1===d.actual_baseline.workflow.git_blob_sha1&&peer.workflow.sha256===d.actual_baseline.workflow.sha256);
  const wantedRunner=["docstring","packet_scope","exact_required_project_selection","source242_complete_target","actual53_physical_custody","actual53_physical_git","historical_identity_count","selected_provider_count","carrier_provider_count","restored_provider_count","finalized_provider_count","authority_provider_count","result_schema","success_label","identity_filename","identity_label","sole242_activation_status"];
  const wantedWorkflow=["workflow_display_name","packet_scope","concurrency_scope","selected_step_name","isolated_root","exact_runner_hash","operative_workflow_path","identity_filename","exact_identity_pin","artifact_scope"];
  add("runner_exact_scope_groups",eq(d.runner_groups.map(x=>x.id),wantedRunner)&&d.runner_group_count===17);
  add("workflow_exact_scope_groups",eq(d.workflow_groups.map(x=>x.id),wantedWorkflow)&&d.workflow_group_count===10);
  for (const [kind,base,current,groups] of [["runner",b.baseline_runner,b.runner,d.runner_groups],["workflow",b.baseline_workflow,b.workflow,d.workflow_groups]]) {
    let forward=base;
    for(const g of groups) {
      add(kind+"_forward_"+g.id,forward.split(g.before).length-1===g.count);
      forward=forward.split(g.before).join(g.after);
    }
    add(kind+"_whole_forward",forward===current);
    let inverse=current;
    for(const g of [...groups].reverse()) {
      add(kind+"_inverse_"+g.id,inverse.split(g.after).length-1===g.count);
      inverse=inverse.split(g.after).join(g.before);
    }
    add(kind+"_whole_inverse",inverse===base);
  }
  add("one_target_and_exact_module",targets.length===1&&targets[0].module==="OneEightLow111FourLowerFiniteExit");
  add("ordered_target_metadata_exact",eq(targets,inputs.ordered_targets));
  const t=targets[0];
  add("source_pin_inventory",eq(t.source_pin,[inventory.source.bytes,inventory.source.sha256])&&t.source_git_sha1===inventory.source.git_blob_sha1);
  add("audit_pin_inventory",eq(t.audit_pin,[inventory.full_audit.bytes,inventory.full_audit.sha256])&&t.audit_git_sha1===inventory.full_audit.git_blob_sha1);
  add("source_import_inventory",eq(t.source_imports,inventory.source_imports));
  add("audit_import_inventory",eq(t.audit_imports,inventory.audit_imports));
  add("source_command_inventory",eq(t.source_commands,inventory.source_queries));
  add("audit_command_inventory",eq(t.audit_commands,inventory.audit_queries));
  add("qualified_source_inventory",eq(t.source_queries,inventory.source_queries.map(x=>{const p=x.split(" ");return[p[0]==="#check"?"check":"axioms","P196.Research.OneEightLow111FourLowerFiniteExit."+p.at(-1)];})));
  add("qualified_audit_inventory",eq(t.audit_queries,inventory.audit_queries.map(x=>{const p=x.split(" ");return[p[0]==="#check"?"check":"axioms","P196.Research.OneEightLow111FourLowerFiniteExitAudit."+p.at(-1)];})));
  add("two_full_literals",t.literal_declarations===2&&inventory.source_public.every(x=>x.arguments===17)&&inventory.audit_public.every(x=>x.arguments===17));
  add("source_peer_exact_current_authority",t.source_review_blob==="efb293f7d5a91859335a50065f48fec39ffb0cbb"&&t.source_review_publication==="03b07e7af74acf008980510a2c8fff404e63836f");
  add("selected_exact37_no_target",selected.length===37&&new Set(selected).size===37&&!selected.includes(t.module)&&selected.at(-1)==="OneEightLow111FourMiddleSuccessor");
  add("six_count_metadata",eq(inputs.count_joins,{historical:53,selected:37,carriers:37,restored:37,finalized:37,authority:37}));
  add("unchanged_resource_metadata",eq(inputs.resources,{memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1})&&eq(template.limits,inputs.resources));
  add("unchanged_outer_budgets",inputs.runner_budget_seconds===750&&inputs.final_reserve_seconds===30&&inputs.job_minutes===14&&inputs.step_minutes===13&&template.runner_budget_seconds===750);
  add("scope_consistency",inputs.scope_id==="242"&&template.scope_id==="242"&&inputs.proposed_root==="research/checkpoints/four-lower-finite-exit-core-hosted242");
  add("workflow_current_alias",b.workflow.includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")')&&inputs.authority.required_peer_alias===inputs.proposed_root+"/CURRENT_CONTROL_REVIEW.json");
  add("fresh_current_authority_null",["current_control_peer","approved_task_id","task","fence","expiresAt","activation_id","reviewed_preparation_commit","operative_ledger"].every(k=>inputs.authority[k]===null)&&inputs.authority.enabled===false);
  add("fresh_template_null",["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task","required_current_control_review"].every(k=>template[k]===null)&&template.enabled===false);
  add("actual_actor797_null_task",eq(template.required_actual_actor,{owner:"bowen",agentNumber:797,task:null,fence:null,expiresAt:null}));
  add("no_provider_target_execution",Object.values(inputs.execution).every(x=>x===0));
  add("template_current_executable_pins",template.approved_runner_sha256===H.fingerprint(b.runner).sha256&&template.approved_workflow_sha256===H.fingerprint(b.workflow).sha256);
  add("inputs_current_executable_pins",eq(inputs.pins.runner,H.fingerprint(b.runner))&&eq(inputs.pins.workflow,H.fingerprint(b.workflow)));
  return {schema:"p196-cap-current242-early-independent-controls-v1",status:"PREIMAGE_OBSERVATIONS_RETAINED_NOT_FINAL_APPROVAL",comparisons:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),rows,known_finding:{id:"CURRENT_RUNNER_STALE_UNRESOLVED_DONOR_DOCSTRING",current_runner:d.current_runner.git_blob_sha1,exact_line:b.runner.split("\n")[1],requires_narrow_author_correction:true},execution:{native:0,controller:0,provider:0,old_suite:0,author_suite:0}};
};
