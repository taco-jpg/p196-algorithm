"use strict";
function checkActual389ParentStateSourceRepair(I,U) {
  const checks=[];
  function check(id,ok,detail){checks.push({id,pass:!!ok,detail:detail===undefined?null:detail});}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ident=s=>U.rawIdentity(U.utf8Encode(s,33554432));
  const ir=ident(I.inverse.body);
  check("inverse_byte_identity",eq(ir,I.inverse.record));
  const V=JSON.parse(I.inverse.body),P=V.source_pool;
  check("inverse_schema",V.schema==="p196-critical-ancestry3-actual389-parent-state-full-inverse-v1");
  check("exact_four_pairs",V.pairs===4&&V.derivations.length===4);
  check("exact_seven_spans",V.stages===7&&V.positions===7&&V.derivations.reduce((n,d)=>n+d.stages.length,0)===7);
  check("eleven_complete_bodies",Object.keys(P).length===11);
  for(const [git,row] of Object.entries(P))
    check("body:"+git,eq(ident(row.body),row.record)&&row.record.computed_git_blob===git);
  const old={},now={};
  for(const d of V.derivations){
    let text=P[d.before_record.computed_git_blob].body;
    old[d.role]=text;
    check("pair_before:"+d.role,eq(ident(text),d.before_record));
    for(let i=0;i<d.stages.length;i++){
      const s=d.stages[i];
      check("stage_before:"+d.role+":"+i,s.role===d.role&&eq(ident(text),s.before));
      check("stage_span:"+d.role+":"+i,Number.isSafeInteger(s.start)&&s.start>=0&&text.slice(s.start,s.start+s.removed.length)===s.removed);
      text=text.slice(0,s.start)+s.inserted+text.slice(s.start+s.removed.length);
      check("stage_after:"+d.role+":"+i,eq(ident(text),s.after)&&P[s.after.computed_git_blob].body===text);
    }
    now[d.role]=text;
    check("pair_after:"+d.role,eq(ident(text),d.after_record)&&eq(d.after_record,V.selected[d.role]));
    for(let i=d.stages.length-1;i>=0;i--){
      const s=d.stages[i];
      check("reverse_span:"+d.role+":"+i,text.slice(s.start,s.start+s.inserted.length)===s.inserted);
      text=text.slice(0,s.start)+s.removed+text.slice(s.start+s.inserted.length);
      check("reverse_identity:"+d.role+":"+i,eq(ident(text),s.before));
    }
    check("whole_reverse:"+d.role,text===old[d.role]);
  }
  check("four_role_names",eq(Object.keys(now).sort(),["host","inactive","spec","workflow"]));
  const O=JSON.parse(old.spec),N=JSON.parse(now.spec),A=JSON.parse(now.inactive),OA=JSON.parse(old.inactive);
  const state="ROOT_BOUND_FAILED385_PRIMARY_FOR_ANCESTRY3_RETRY";
  const guard=/def require_parent\(spec\):\n    require\(spec\["state"\] == "([^"]+)"\n            and spec\["root_authority_source_pending"\] is False,/.exec(now.host);
  check("literal_parent_guard_present_once",!!guard&&(now.host.match(/def require_parent\(spec\):/g)||[]).length===1);
  check("parent_guard_state_is_bound_past_authority",!!guard&&guard[1]===state);
  check("historical_source_state_is_exact_failed_label",O.state==="INACTIVE_SOURCE_ONLY_GENUINE385_AND_EXACT_REPAIRED_COMPONENT_BOUND");
  check("historical_entry_predicate_false",!!guard&&O.state!==guard[1]&&O.root_authority_source_pending===false);
  check("corrected_entry_predicate_true",!!guard&&N.state===guard[1]&&N.root_authority_source_pending===false);
  const onlyState=JSON.parse(old.spec);onlyState.state=state;
  check("only_spec_state_semantically_changes",eq(onlyState,N));
  check("only_spec_state_bytes_change",old.spec.replace('"state": "'+O.state+'"','"state": "'+state+'"')===now.spec);
  const oldSpec=V.historical.spec.computed_git_blob,newSpec=V.selected.spec.computed_git_blob;
  check("only_host_SPEC_GIT_bytes_change",old.host.replace('SPEC_GIT = "'+oldSpec+'"','SPEC_GIT = "'+newSpec+'"')===now.host);
  check("selected_host_exact_spec_pin",(now.host.match(/SPEC_GIT = "([0-9a-f]{40})"/)||[])[1]===newSpec);
  check("host_load_spec_still_hashes_whole_spec",now.host.includes('require(record["computed_git_blob"] == SPEC_GIT'));
  check("load_spec_schema_unchanged",N.schema===O.schema&&N.schema==="p196-critical-ancestry3-recovery385-host-spec-v1");
  const expectedWorkflow=old.workflow.replace(V.historical.host.computed_git_blob,V.selected.host.computed_git_blob).replace(oldSpec,newSpec);
  check("only_workflow_two_pins_change",now.workflow===expectedWorkflow);
  check("workflow_preflight_still_precedes_run",now.workflow.indexOf("ancestry3_host.py preflight")<now.workflow.indexOf("ancestry3_host.py run"));
  check("workflow_caps_literal",now.workflow.includes("timeout-minutes: 90")&&now.workflow.includes("ulimit -v 8388608")&&now.workflow.includes("3300s python"));
  const expectedInactive=JSON.parse(old.inactive);
  expectedInactive.spec_git_blob=V.selected.spec.computed_git_blob;
  expectedInactive.controller_git_blob=V.selected.host.computed_git_blob;
  expectedInactive.workflow_git_blob=V.selected.workflow.computed_git_blob;
  check("only_inactive_three_pins_change",eq(A,expectedInactive));
  check("inactive_state_is_still_inactive",A.state===OA.state&&A.state==="INACTIVE_SOURCE_ONLY");
  for(const key of ["base_commit","root_host_review","fresh_carrier_clearance"])
    check("current_activation_slot_NULL:"+key,A[key]===null&&OA[key]===null);
  check("no_actual_activation_authored",I.actual_activation_authored===false);
  check("activation_active_state_remains_separate",now.host.includes('activation["state"] == "'+state+'"'));
  check("activation_controls_still_required",now.host.includes('for key in ("base_commit","root_host_review","fresh_carrier_clearance"):'));
  check("base_inactive_template_join_literal",now.host.includes('template.update(state="INACTIVE_SOURCE_ONLY",base_commit=None,root_host_review=None,fresh_carrier_clearance=None)'));
  check("source_preflight_first_requires_parent",now.host.includes("def source_preflight(spec, raw):\n    require_parent(spec)\n"));
  const main=now.host.slice(now.host.indexOf("def main():"));
  check("main_preflight_before_host_constructor",main.indexOf("source_preflight(spec,raw)")>=0&&main.indexOf("source_preflight(spec,raw)")<main.indexOf("host = AncestryRuntimeHost"));
  check("main_preflight_before_host_run",main.indexOf("source_preflight(spec,raw)")<main.indexOf("host.run()"));
  const start=now.host.indexOf("    def run(self):"),end=now.host.indexOf("\n    def ",start+1);
  const run=now.host.slice(start,end);
  check("run_first_parent_validation",run.indexOf("require_parent(self.spec)")>=0&&run.indexOf("require_parent(self.spec)")<run.indexOf("self.current_job("));
  check("run_provider_acquire_after_parent_guard",run.indexOf("require_parent(self.spec)")<run.indexOf("self.acquire(")&&run.indexOf("self.acquire(")>=0);
  const frozenKeys=["parent","retained382","retained378","retained_companion","producer","current_parent_producer","component","runtime","foundation","compact320","limits","counts","native_limits","native_group_caps","native_prior_debits","source_files","output_raw_contract","host_binding_export","future"];
  for(const key of frozenKeys)check("unchanged_operational_scope:"+key,key in N&&eq(O[key],N[key]));
  check("source_closure_count_literal",N.source_files.length===29&&N.source_file_count===29&&N.source_preflight_count===32);
  check("exact_component_controller",N.component.controller.computed_git_blob==="376eda641705c9bbc5036f77544311f4a6c11a68");
  check("exact_component_scope",N.component.scope.computed_git_blob==="a52234ceac304b6dfc28ec571af82e3aad8d379b");
  check("exact_component_inactive",N.component.inactive_binding.computed_git_blob==="4e60750cb4f79e913748699daa80479d6efc93b2");
  check("same_native_prior",eq(N.native_prior_debits,{attempts:2,wall_seconds:171,cpu_seconds:144}));
  check("same_native_caps",eq(N.native_group_caps,{wall_seconds:1200,cpu_seconds:1200}));
  check("same_native_scope",N.counts.new_modules===3&&N.counts.full_endpoints===6&&N.counts.explicit_arguments===27&&N.counts.native_stages===9&&N.counts.success_native_originals===67);
  check("same_parent_artifact",N.parent.artifact.id===17987990899&&N.parent.artifact.bytes===1831189599);
  check("same_parent_native_failure_authority",N.parent.root_recovery_authority_record.computed_git_blob==="2185c8c4624c0083b922b849e1c0d425774fa139"&&N.parent.native_admission===false);
  check("new_current_execution_stays_NULL",Object.values(N.future).every(v=>v===null));
  check("old_runtime_history_retained",Object.keys(V.historical).length===4&&I.history.failed_source_preserved===true);
  check("old_gate_entry_applicability_invalidated",I.history.old_author_and_peer_entry_applicability==="INVALIDATED_BY_EXACT_SPEC_STATE_MISMATCH");
  check("no_old_gate_replayed",I.operations.old_author_gate===0&&I.operations.old_independent_gate===0);
  check("no_runtime_or_native_or_actual_invocation",I.operations.python===0&&I.operations.lean===0&&I.operations.native===0&&I.operations.actual_reader===0&&I.operations.decoder===0&&I.operations.synthetic_fixture===0);
  check("no_original_or_endpoint_or_ref_operation",I.operations.original_log_requests===0&&I.operations.artifact_requests===0&&I.operations.ref_mutations===0&&I.operations.activation===0);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-critical-ancestry3-actual389-state-repair-source-checks-v1",status:failed.length?"FAIL_SOURCE_ONLY":"PASS_SOURCE_ONLY_STATE_AND_EXACT_PIN_REPAIR",checks,passed:checks.length-failed.length,failed:failed.length,counts:{pairs:4,spans:7,complete_pool_bodies:11},selected:V.selected,historical:V.historical,qualification:"This checks literal source predicates and exact reversible byte edits. It does not execute Python, host preflight, native code, actual readers, or any current or synthetic fixture.",new_native_acceptance:false,operations:I.operations};
}
