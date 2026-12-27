"use strict";
// Static delta checks only. No Python, Lean, provider, filesystem or ref actions.
function verifySixRetry1200Actual336Binding(input,U) {
  const checks=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  function check(name,value,detail) {
    checks.push({name,passed:!!value,...(detail===undefined?{}:{detail})});
    if(!value) throw Error("Failed: "+name);
  }
  function sameRecord(a,b) {
    return a && b && a.bytes===b.bytes && a.sha256===b.sha256 &&
      (a.computed_git_blob||a.git_blob)===(b.computed_git_blob||b.git_blob);
  }
  const d=input.delta, roles={};
  check("Exact bounded eight-pair delta",d.full_pairs===8&&d.files.length===8&&d.stages===24&&d.positions===24);
  check("Historical packets remain explicit",
    d.baseline_component_index==="7fa42f5262ccbeef66223392b1532c8e54a31b1a"&&
    d.baseline_component_peer113==="bb3ea07119912d5a990fb8560144c1fb8f38db26"&&
    d.baseline_parameterized_host_index==="a70beb2df02b434187a0bd8a8f8ba14720de78a0");
  let stages=0,positions=0;
  for(const f of d.files) {
    check(f.role+" complete before/after identities",eq(id(f.before.raw),f.before.identity)&&eq(id(f.after.raw),f.after.identity));
    let current=f.before.raw;
    for(const s of f.stages) {
      if(!eq(id(current),s.before))throw Error("Stage before identity: "+s.label);
      let shift=0;
      for(const p of s.positions) {
        if(current.slice(p.before_offset+shift,p.before_offset+shift+s.old.length)!==s.old)
          throw Error("Forward span: "+s.label);
        current=current.slice(0,p.before_offset+shift)+s.new+current.slice(p.before_offset+shift+s.old.length);
        shift+=s.new.length-s.old.length;
      }
      if(!eq(id(current),s.after))throw Error("Stage after identity: "+s.label);
      stages++;positions+=s.positions.length;
    }
    check(f.role+" exact forward reconstruction",current===f.after.raw);
    for(const s of [...f.stages].reverse()) {
      for(const p of [...s.positions].reverse()) {
        if(current.slice(p.after_offset,p.after_offset+s.new.length)!==s.new)
          throw Error("Reverse span: "+s.label);
        current=current.slice(0,p.after_offset)+s.old+current.slice(p.after_offset+s.new.length);
      }
      if(!eq(id(current),s.before))throw Error("Reverse identity: "+s.label);
    }
    check(f.role+" exact inverse reconstruction",current===f.before.raw);
    roles[f.role]=f;
  }
  check("Complete declared stage totals",stages===24&&positions===24);
  const oldScope=JSON.parse(roles.component_scope.before.raw),scope=JSON.parse(roles.component_scope.after.raw);
  const oldController=roles.component_controller.before.raw,controller=roles.component_controller.after.raw;
  const oldBinding=JSON.parse(roles.component_binding.before.raw),binding=JSON.parse(roles.component_binding.after.raw);
  const oldSpec=JSON.parse(roles.host_spec.before.raw),spec=JSON.parse(roles.host_spec.after.raw);
  const host=roles.host_host.after.raw,selector=roles.host_selector.after.raw,wf=roles.host_workflow.after.raw;
  const activation=JSON.parse(roles.host_activation.after.raw);
  const changed=JSON.parse(roles.component_scope.after.raw);
  delete changed.retry_budget.cumulative_native_group_caps;
  check("Only the1200 group-cap scope field is added",eq(changed,oldScope)&&roles.component_scope.stages.length===1);
  check("Original1800 caps and limits remain exact",
    eq(scope.limits,oldScope.limits)&&scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800&&
    eq(scope.retry_budget.original_aggregate_caps,{wall_seconds:1800,cpu_seconds:1800}));
  check("Exact1200 wall andCPU group ceilings",
    eq(scope.retry_budget.cumulative_native_group_caps,{wall_seconds:1200,cpu_seconds:1200}));
  check("Existing76 debit and unknown measured priorCPU remain exact",
    eq(scope.retry_budget.aggregate_debit,{wall_seconds:76,cpu_seconds:76})&&scope.retry_budget.prior_cpu_is_measured===false&&
    eq(scope.retry_history,oldScope.retry_history)&&scope.retry_history.completed_child_cpu_seconds===null);
  for(const k of ["targets","fixed_input_files","helpers","allowed_axioms","runtime","counts","duplicate_audit_observation","dependency_closure","merged_parent_objects","merged_parent_context"])
    check("Unchanged component "+k,eq(scope[k],oldScope[k]));
  check("Exact six/eight/114/18 mathematical scope",
    scope.targets.length===6&&eq(scope.targets.map(r=>r.full_statements.map(s=>s.explicit_arguments)),[[18],[18],[18],[0,6,18],[18],[18]])&&
    scope.targets.reduce((n,r)=>n+r.full_statements.length,0)===8&&
    scope.targets.reduce((n,r)=>n+r.full_statements.reduce((m,s)=>m+s.explicit_arguments,0),0)===114&&
    scope.counts.native_stages===18);
  check("Exact load_spec1200 validation",
    controller.includes('and budget["cumulative_native_group_caps"] == {"wall_seconds": 1200, "cpu_seconds": 1200}'));
  const start=controller.indexOf("class OriginalSix("),rem=controller.slice(start).split("    def remaining(self):\n")[1].split("\n    def ")[0];
  const required=[
    "        wall, cpu = super().remaining()",
    '        group = self.scope["retry_budget"]["cumulative_native_group_caps"]',
    '        wall = min(wall, group["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall))',
    '        cpu = min(cpu, group["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu))',
    '        debit = self.scope["retry_budget"]["aggregate_debit"]',
    '        wall -= debit["wall_seconds"]',
    '        cpu -= debit["cpu_seconds"]'
  ];
  check("Cap original allowances before both unchanged debits",required.every((s,i)=>rem.includes(s)&&(i===0||rem.indexOf(required[i-1])<rem.indexOf(s))));
  check("No new stage/module counter or routing change",
    roles.component_controller.stages.length===5&&
    roles.component_controller.stages.map(s=>s.label).join("|")==="Exact updated scope pin|Validate exact1200 group ceilings|Apply group cap before existing76/76 debit|Exact stricter wall failure label|Exact stricter CPU failure label");
  for(const used of [0,1,55.48592160499999,75.52999188999999,1123,1124,1200]) {
    const left=1800-used,allowance=Math.min(left,1200-(1800-left))-76;
    check("Allowance arithmetic at used="+used,Math.abs(allowance-(1124-used))<1e-9&&used+Math.max(0,allowance)+76<=Math.max(1200,used+76)+1e-9);
  }
  check("Fail closed at exhausted wall andCPU",
    rem.includes('require(wall > 0,')&&rem.includes('require(cpu >= 1,')&&rem.includes("        return wall, cpu"));
  check("Original superclass allowance semantics retained",
    input.evidence.unchanged_engine.identity.computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"&&
    input.evidence.unchanged_engine.raw.includes('self.limits["overall_wall_seconds"]')&&
    input.evidence.unchanged_engine.raw.includes('resource.getrusage(resource.RUSAGE_CHILDREN)'));
  const oldB={...binding,controller_record:oldBinding.controller_record,scope_record:oldBinding.scope_record};
  check("Inactive component binding changes only two pins",eq(oldB,oldBinding)&&roles.component_binding.stages.length===2);
  check("Component inactive current controls remainNULL",
    ["source_commit","base_commit","run_id","job_id","attempt","root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"].every(k=>binding[k]===null));
  check("Component byte records agree",
    sameRecord(binding.controller_record,roles.component_controller.after.identity)&&
    sameRecord(binding.scope_record,roles.component_scope.after.identity)&&
    sameRecord(spec.component.controller,roles.component_controller.after.identity)&&
    sameRecord(spec.component.spec,roles.component_scope.after.identity)&&
    sameRecord(spec.component.binding_template,roles.component_binding.after.identity));
  check("Host only selected pins and truthful opening description change",
    roles.host_host.stages.length===5&&roles.host_host.stages.slice(1).every(s=>/^[0-9a-f]{40}$/.test(s.old)&&/^[0-9a-f]{40}$/.test(s.new)));
  check("Selector implementation unchanged except authenticated HOST record",
    roles.host_selector.stages.length===1&&selector.includes(JSON.stringify(roles.host_host.after.identity)));
  check("Workflow changes only four dependent hash positions",
    roles.host_workflow.stages.length===4&&roles.host_workflow.stages.every(s=>s.old.replace(/[0-9a-f]{40}/g,"PIN")===s.new.replace(/[0-9a-f]{40}/g,"PIN")));
  check("All six body/source audits remain in literal existing input selection",
    spec.source_files.length===42&&oldSpec.source_files.length===42&&spec.source_files.every((r,i)=>
      ["/original18_six.py","/scope.json","/run-binding.inactive.json"].some(p=>r.path.endsWith(p))?
        r.path===oldSpec.source_files[i].path:eq(r,oldSpec.source_files[i])));
  check("Exactly three input records changed",
    spec.source_files.filter((r,i)=>!eq(r,oldSpec.source_files[i])).length===3);
  check("Host scope, paths, all finite caps, exports and strict supplier sets unchanged",
    ["counts","paths","limits","native_limits","preparation_limits","parent_raw_export","companion","output_raw_contract","compact_parent"].every(k=>eq(spec[k],oldSpec[k]))&&
    ["base_modules","retained_modules","retained_context_paths","individually_admitted_suppliers"].every(k=>eq(spec.strict_input_selection[k],oldSpec.strict_input_selection[k])));
  check("Historical peer is qualified and new resource delta remains distinct",
    spec.native_component_unchanged===false&&spec.component.resource_control_amendment.baseline_peer113_applies_to_previous_source===true&&
    spec.component.resource_control_amendment.independent_delta_review===null&&input.baseline.old_suites_rerun===false);
  for(const [name,r] of Object.entries(input.evidence))check("Exact whole evidence "+name,eq(id(r.raw),r.identity));
  const review=JSON.parse(input.evidence.root_actual336_review.raw),rawIndex=JSON.parse(input.evidence.actual336_raw13_index.raw),
        attempt=JSON.parse(input.evidence.actual336_attempt.raw),p=spec.parent;
  check("Bind actual Root failure review, never decoder as authority",
    input.evidence.root_actual336_review.identity.computed_git_blob==="18be3f7a0365a189509cda41b80a03d0d14a4980"&&
    p.root_custody_review===input.evidence.root_actual336_review.identity.computed_git_blob&&
    review.status==="FAILED_FIRST_A0_COMPILE_NO_FRESH_ACCEPTANCE");
  check("Observed actual336 source/base/run/job/attempt exact",
    p.source_commit===review.actual.source&&p.base_commit===review.actual.base&&p.run_id===review.actual.run&&
    p.job_id===review.actual.job&&p.attempt===review.actual.attempt&&
    p.source_commit==="a3cb5184dc531f0cd1bc0483eae8bad4e5f3ef26"&&p.run_id===52067508855&&p.job_id===160994461643&&p.attempt===1);
  const art=review.output_artifact_metadata.find(r=>r.id===p.artifact.id),
        primary=review.output_artifact_metadata.find(r=>r.id===p.primary_artifact.id);
  check("Only genuine reserved companion artifact17959615141",
    p.artifact.id===17959615141&&art&&p.artifact.bytes===art.size_in_bytes&&"sha256:"+p.artifact.sha256===art.digest&&
    art.workflow_run.head_sha===p.source_commit&&art.workflow_run.id===p.run_id);
  check("Separate observed primary retained as provenance only",
    primary&&p.primary_artifact.bytes===primary.size_in_bytes&&"sha256:"+p.primary_artifact.sha256===primary.digest&&
    p.primary_artifact.id===17959101617&&p.primary_artifact.id!==p.artifact.id);
  check("Exact original manifest and primary binding observations",
    sameRecord(p.manifest_record,review.console_companion_signal.manifest_record)&&
    sameRecord(p.primary_binding_record,review.console_custody_signal.binding_record)&&
    p.manifest_member===review.console_companion_signal.manifest_member);
  check("Exact138+1 original companion members and496 primary payloads",
    p.selected_existing_files===138&&p.regular_files===139&&p.total_uncompressed_bytes===671801460&&p.primary_payload_files===496&&
    p.selected_existing_files===review.console_companion_signal.selected_existing_files&&
    p.regular_files===review.console_companion_signal.regular_files_including_manifest&&
    p.total_uncompressed_bytes===review.console_companion_signal.total_bytes_including_manifest&&
    p.primary_payload_files===review.console_custody_signal.files);
  check("Genuine failed attempt is preserved with no acceptance",
    p.observed_attempt_present===true&&sameRecord(p.observed_native_attempt_record,input.evidence.actual336_attempt.identity)&&
    p.observed_attempt_status===attempt.status&&attempt.status==="FAILED_NO_FULL_A0_CORE14_ACCEPTANCE"&&
    eq(attempt.accepted_fresh_modules,{})&&attempt.source_commit===p.source_commit&&attempt.run_id===p.run_id&&attempt.job_id===p.job_id);
  check("Host outcome matches exact console observation",
    p.observed_host_status===review.console_companion_signal.original_host_status&&p.observed_host_status==="FAILED_NO_FULL_A0_CORE14_ACCEPTANCE");
  check("Raw13 proves no complete A0 acceptance was exported",
    rawIndex.raw_files===13&&rawIndex.files.length===13&&rawIndex.files.some(r=>r.member==="attempt-result.json")&&
    !rawIndex.files.some(r=>r.member==="a0-core14-acceptance.json")&&
    p.observed_acceptance_present===false&&p.observed_acceptance_record===null&&p.observed_acceptance_status===null);
  check("Artifact-only originals are explicitly unheld",
    input.authority.parent_manifest_body===null&&input.authority.parent_primary_binding_body===null&&input.authority.parent_archive_body===null&&
    spec.parent_binding_evidence.body_state.companion_manifest==="ARTIFACT_ONLY_NOT_FETCHED"&&
    spec.parent_binding_evidence.body_state.primary_binding==="ARTIFACT_ONLY_NOT_FETCHED"&&
    review.original_acquisition.output_companion==="UNREQUESTED_ROOT179_RESERVED");
  check("Root original332 closed request lineage is retained",
    eq(spec.parent_binding_evidence.current332_requests_closed,{archive_endpoint:1,storage_transfer:1})&&
    review.original_acquisition.compact332.state==="CLOSED");
  check("No A0 object or endpoint enters the strict six context",
    p.scope_installed_into_six===0&&spec.strict_input_selection.external_A0_objects_installed===0&&
    spec.parent_binding_evidence.fresh_A0_acceptance===false&&spec.parent_binding_evidence.A0_objects_imported===0);
  check("Known producer code identities remain literal",
    ["actual_selector_record","actual_producer_controller_record","actual_producer_spec_record","actual_producer_workflow_record"].every(k=>
      p[k]&&/^[0-9a-f]{40}$/.test(p[k].computed_git_blob))&&
    p.actual_selector_record.computed_git_blob==="fc7aaddaa8020483fa07cc8362042a7c830ed0a3"&&
    p.actual_producer_controller_record.computed_git_blob==="e6d72d14f956efd8015f396997c2912d75c168b6"&&
    p.actual_producer_spec_record.computed_git_blob==="2180cc2a30ff72b2b15c7befb0d07aa02df4fcc2");
  check("Current execution/output authority remainsNULL",
    Object.values(spec.future).every(v=>v===null)&&
    ["observed_artifact","observed_manifest_record","observed_existing_files","observed_total_bytes"].every(k=>spec.companion[k]===null)&&
    Object.values(input.authority).every(v=>v===null));
  check("Activation binds only parent plus selected code",
    activation.state==="INACTIVE_SOURCE_ONLY"&&activation.parent_artifact_id===17959615141&&
    ["base_commit","root_host_review","fresh_carrier_clearance"].every(k=>activation[k]===null)&&
    activation.controller_git_blob===roles.host_host.after.identity.computed_git_blob&&
    activation.spec_git_blob===roles.host_spec.after.identity.computed_git_blob&&
    activation.selector_git_blob===roles.host_selector.after.identity.computed_git_blob&&
    activation.workflow_git_blob===roles.host_workflow.after.identity.computed_git_blob);
  check("No execution or original endpoint in this author task",Object.values(input.operations).every(v=>v===0));
  return {schema:"p196-six-retry-1200-actual336-binding-author-checks-v1",status:"PASS",passed:checks.length,failed:0,
    scope:{modules:6,endpoints:8,arguments:114,stages:18,full_inverse_pairs:8,inverse_stages:24,inverse_positions:24},
    resource:{original_caps:{wall_seconds:1800,cpu_seconds:1800},group_caps:{wall_seconds:1200,cpu_seconds:1200},
      unchanged_prior_charge:{wall_seconds:76,cpu_seconds:76},maximum_new_allowance_before_current_usage:1124,measured_prior_cpu:null},
    qualification:"Static exact-source, inverse and observed-binding checks only. No native result, Python execution, old suite rerun or artifact-body availability is asserted.",checks};
}
