function staticIntake(input,H) {
  const checks=[];
  function check(name,ok,detail){checks.push({name,pass:Boolean(ok),detail});if(!ok)throw Object.assign(new Error(name),{checks});}
  const files=Object.fromEntries(input.files.map(f=>[f.path,f]));
  for(const f of input.files){
    const p=H.textPin(f.raw);
    check("exact-bytes:"+f.path,p.git_blob===f.pin.git_blob&&p.sha256===f.pin.sha256&&p.bytes===f.pin.bytes,{pin:p});
    check("whole-read:"+f.path,f.pin.genuine_read===true&&f.pin.full_readback===true,{reader:f.pin.reader});
  }
  const src=files["sources/P196/Direct196Nongrowth/NHighFiveRemainingOParents.lean"];
  const aud=files["audit/ImportedAudit.lean"];
  const d=JSON.parse(files["DEPENDENCIES.json"].raw);
  const stages=JSON.parse(files["PROPOSED_STAGES.json"].raw);
  const peer=JSON.parse(files["evidence/INDEPENDENT437_REPORT.json"].raw);
  const o=JSON.parse(files["evidence/O35_RESULT.json"].raw);
  const op=JSON.parse(files["evidence/O35_ORIGINAL_PLAN.json"].raw);
  const nr=JSON.parse(files["evidence/NHIGH_REVIEWED_RECOVERY_R1_COMPLETE.json"].raw);
  check("selected-source-and-audit",src.pin.git_blob===input.selected.source&&aud.pin.git_blob===input.selected.audit,{source:src.pin.git_blob,audit:aud.pin.git_blob});
  check("exact-two-direct-imports",JSON.stringify(src.raw.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import P196.Direct196Nongrowth.NOneOneTwoTwoHighParents","import P196.Direct196Nongrowth.OElevenSavedRankCuts"]),null);
  check("existing-full12-peer-reused",peer.public_interface.count===12&&peer.public_interface.same_supplied_witnesses===true&&peer.public_interface.whole_parent_result===true&&peer.public_interface.full_audit===true&&peer.comparison.passed===14&&peer.comparison.failed===0,{peer_report:files["evidence/INDEPENDENT437_REPORT.json"].pin});
  check("existing-five-correlations",peer.surviving_correlations.length===5,{correlations:peer.surviving_correlations,scope:"Receipt metadata only; no scalar reproof"});
  check("O35-threepass-exact-source",o.status==="THREEPASS"&&o.source.git_blob===d.direct_dependencies[1].source.git_blob&&o.stages.length===3&&o.stages.every(x=>x.returncode===0&&!x.timed_out)&&o.same_object_verified===true,{result:files["evidence/O35_RESULT.json"].pin});
  check("O35-recorded-runtime-matches",op.runtime.lean.sha256===d.historical_runtime_binding.runtime36_compiler_sha256&&op.runtime.checker.sha256===d.historical_runtime_binding.runtime36_checker_sha256,{current_copy_verification:null});
  check("NHigh-no-admission-in-held-recovery",nr.allocation===null&&nr.final_activation===null&&nr.old_actual_cost===null&&d.direct_dependencies[0].object===null&&d.direct_dependencies[0].current_terminal_result===null,{status:nr.status});
  check("disabled-execution-fields",d.execution.enabled===false&&Object.entries(d.execution).every(([k,v])=>k==="enabled"||v===null),d.execution);
  check("disabled-stage-proposal",stages.status==="DISABLED"&&stages.claim===null&&stages.allocation===null&&stages.activation===null&&stages.root_binding===null&&stages.compiler_binding===null&&stages.checker_binding===null,null);
  check("three-stages-target-only",stages.proposed_stages.length===3&&stages.proposed_stages[0].argv.at(-1)==="P196/Direct196Nongrowth/NHighFiveRemainingOParents.lean"&&stages.proposed_stages[1].argv.at(-1)===stages.module&&stages.proposed_stages[2].argv.at(-1)==="ImportedAudit.lean",null);
  check("no-executable-native-controller",d.execution.controller===null&&stages.policy.live_fence_and_allocation_required===true,null);
  check("no-prior-charge-reset",stages.policy.current_target_prior_active_seconds===null&&stages.policy.current_target_remaining_seconds===null&&stages.policy.NHigh_prior_active_seconds===null,null);
  check("no-scope-replay",Object.values(d.current_preparation).every(x=>x===0)&&stages.policy.dependencies_reexecuted===0,null);
  check("recorded-transitive-context-eight",d.accepted_transitive_context.length===8&&d.accepted_transitive_context.every(x=>x.current_copy===null&&x.provider_execution_authorized===false),null);
  check("whole-checkpoint-reference-qualified",input.checkpoint_full_read_reference.genuine_read===true&&input.checkpoint_full_read_reference.full_readback===true,{raw_not_duplicated_in_input:true,selected_extract_included:true});
  return {schema:"p196-387-N-five-static-intake-report-v1",status:"PASS_DISABLED_STAGED_INTAKE",checks,passed:checks.length,failed:0,scope:"Byte custody, existing-receipt metadata and disabled package consistency only",new_mathematical_proofs:0,new_source_peer_claim:false,new_native_invocations:0,provider_executions:0,author_or_ancestor_replays:0};
}
