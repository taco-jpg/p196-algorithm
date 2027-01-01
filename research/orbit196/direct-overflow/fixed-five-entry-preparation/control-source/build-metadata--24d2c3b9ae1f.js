return (function(I,H){
  const copy=x=>JSON.parse(JSON.stringify(x)),J=x=>JSON.stringify(x,null,2)+"\n";
  const M=JSON.parse(I.outcome_map.body),N=JSON.parse(I.native_plan.body),A=JSON.parse(I.native_activation.body);
  const P=copy(JSON.parse(I.scaffold.plan.body)),F=P.fixed_sources,native=JSON.parse(I.native_run.body);
  const diagnostic=suffix=>{const ds=M.diagnostics.filter(x=>x.path.endsWith(suffix));if(ds.length!==1)throw Error("Exact diagnostic suffix "+suffix);return ds[0];};
  const complete=suffix=>{const d=diagnostic(suffix);if(!d.complete)throw Error("Incomplete "+suffix);const b=I.complete_diagnostics.find(x=>x.pin.git_blob===d.original_member.git_blob);if(!b)throw Error("Missing "+suffix);return JSON.parse(b.body);};
  const marker=source=>complete("/"+source+".json"),pinClean=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
  const outPrefix="p196-root972-fixed-five-queue2-preflight-repair-";
  P.status="DISABLED_BOUND_ACTUAL_QUEUE2_PARTIAL_AWAITING_DISTINCT_REVIEW";P.execution_authorized=false;
  P.original_artifact={run:M.run,job:M.job,head:M.head,run_attempt:native.run_attempt,conclusion:native.conclusion,artifact:M.artifact.id,archive_bytes:M.artifact.size_in_bytes,archive_sha256:M.artifact.digest.slice(7),expected_file_count:648};
  P.original_outcome_status=M.status;
  for(const key of Object.keys(P.native_controls))P.native_controls[key].pin=copy(N.fresh[key]);
  P.native_hosted_plan=copy(I.native_plan.pin);P.native_activation=copy(I.native_activation.pin);
  P.native_final_review=copy(I.native_final_review.pin);P.native_adapter_review=copy(I.native_adapter_review.pin);
  P.native_evidence_profile={workflow:native.path,packet:"research/checkpoints/root972-fixed-five-queue2-preflight-repair",output_prefix:outPrefix,original_counts:[14,8,16],additional_transport_count:10,qualification:"Exact corrected queue2 preflight-repair evidence layout. Original run 53031160724 and all immutable frozen controls are bound. Publication remains disabled pending distinct review and Root activation."};
  const prepare=complete("/queue_copy_prepare/STDOUT.txt");
  Object.assign(P.aggregate_expectations,{queue_result:pinClean(M.completion.result),queue_completion:pinClean(diagnostic("/evidence/QUEUE_COMPLETION.json").original_member),queue_ready:pinClean(prepare.ready),queue_started:pinClean(marker(F[0].source.git_blob).queue_started),queue_observation:pinClean(diagnostic("/QUEUE_OBSERVATION.json").original_member),queue_entry_process:pinClean(diagnostic("/fixed_queue_entry/PROCESS_RESULT.json").original_member),envelope_failure:pinClean(diagnostic("/ENVELOPE_FAILURE.json").original_member)});
  P.source_expectations=F.map(f=>{const row=M.per_source.find(x=>x.source===f.source.git_blob);if(!row)throw Error("Missing source");const s=row.source;return{source:s,module:f.module,recorded_state:row.accepted?"ACCEPTED_FOUR_GATES":"FAILED_CONSUMED",expected_report:pinClean(row.result),expected_completion:pinClean(diagnostic("/"+s+"/COMPLETION.json").original_member),expected_consumption:pinClean(row.source_consumption),expected_ready:pinClean(marker(s).ready),expected_object:null};});
  P.expected_qualified_sources=copy(M.completion.accepted);P.expected_aggregate_status=M.completion.status;
  P.expected_native_processes=M.completion.native_processes;P.expected_provider_executions=0;P.actual_outcome_map=copy(I.outcome_map.pin);
  P.original_context.qualification="Original copy-only preparation recorded 85 initial providers, 185 context files and 1497 runtime files. The 36 donor8 fixture paths remain test-only and outside this native context. Full READY/provider identity joins are required again from the original archive before any blob POST; no provider is executed.";
  P.preceding_control_only_failure={run:53029487255,job:164202142686,head:"792f4b60b79a27dec21e423b0c817e239f0f26b4",failure:copy(I.preflight_predecessor_failure.pin),qualification:"The original earlier queue2 attempt failed its pure transport expectations before archive acquisition and all five source entries. It is preserved as history only, and its artifact/log endpoint is not requested."};
  P.qualification="Disabled copy-only publication for original run 53031160724: four sources passed their original four gates; ActualFiveParent a060 was consumed and failed compile. All five were consumed, seventeen native processes ran and no provider executed. This publisher only verifies and copies original bytes. Whole original reports, READY records, promotions and dual object copies must pass immutable identity and qualification checks before any POST. No new source acceptance, provider replay, native call or test call is performed.";
  P.freeze_required=[
    "Only Root may select this disabled plan after a distinct publisher review and a sole-parent, only-ACTIVATE authorization.",
    "All actual run, artifact, fixed source-state, source/report/consumption/completion/READY, original-control and known diagnostic pins are immutable. The four object identities remain intentionally derived from their pinned complete original reports, then verified against both original object copies and original promotions before any POST.",
    "The only final selection changes are plan.status to ROOT_SELECTED_ORIGINAL_FIXED_FIVE_EVIDENCE and plan.execution_authorized to true, followed by exact PLAN_PIN and workflow bootstrap/run-pin propagation. The new independent publisher report and actual sole parent are bound only in ACTIVATE.",
    "Retain the original four accepted outcomes and the original consumed compile failure. Failed or unqualified objects are never posted, and missing files alone never establish non-entry.",
    "All original archive/member/POST/terminal limits, no-retry rules, manifest-last order and complete post-readbacks remain unchanged."];
  const roles=[],root="fixed_five_native_queue2_v1",context="local_firstentry_646137_v2/contexts/fixed_five2_v1",out=outPrefix+M.run;
  const common={queue_ready:context+"/QUEUE_READY.json",queue_started:root+"/QUEUE_STARTED.json",queue_result:root+"/evidence/QUEUE_RESULT.json",queue_completion:root+"/evidence/QUEUE_COMPLETION.json",queue_dispatch:out+"/QUEUE_DISPATCH_ONCE.json",queue_observation:out+"/QUEUE_OBSERVATION.json",queue_entry_process:out+"/fixed_queue_entry/PROCESS_RESULT.json",envelope_failure:out+"/ENVELOPE_FAILURE.json",transport:out+"/TRANSPORT.json",prepare_process:out+"/queue_copy_prepare/PROCESS_RESULT.json",prepare_stdout:out+"/queue_copy_prepare/STDOUT.txt",prepare_stderr:out+"/queue_copy_prepare/STDERR.txt",queue_entry_stdout:out+"/fixed_queue_entry/STDOUT.txt",queue_entry_stderr:out+"/fixed_queue_entry/STDERR.txt"};
  for(const [role,suffix]of Object.entries(common))roles.push({role,suffix});
  for(const name of P.original_preflights.map(r=>r.directory))roles.push({role:name+"_process",suffix:out+"/"+name+"/PROCESS_RESULT.json"},{role:name+"_stderr",suffix:out+"/"+name+"/STDERR.txt"});
  for(const f of F){const s=f.source.git_blob,b=root+"/evidence/"+s;
    for(const [role,file]of [["report","LEAN_VERIFICATION.json"],["completion","COMPLETION.json"],["ready","READY.json"],["promotion","PROMOTION.json"],["skipped","SKIPPED.json"],["control_failure","QUEUE_CONTROL_FAILURE.txt"],["local_exception","LOCAL_EXCEPTION.txt"],["rejected_object_removal","REJECTED_OBJECT_REMOVAL.json"]])roles.push({role:s+"/"+role,suffix:b+"/"+file});
    roles.push({role:s+"/source_consumption",suffix:"local_first_entry_consumption/"+s+".json"});
    for(const[k,label]of [["compile","compile"],["default_replay","default_same_object_replay"],["imported_axiom_audit","imported_axiom_audit"],["full_literal_audit","full_literal_audit"]])roles.push({role:s+"/stage_"+k,suffix:b+"/logs/01_"+f.module+"_"+label+".log"});
    const o=f.module.replaceAll(".","/")+".olean";roles.push({role:s+"/accepted_object",suffix:b+"/objects/"+o},{role:s+"/work_object",suffix:context+"/work/objects/"+o});
  }
  roles.push({role:"staged_transport_tests",suffix:out+"/STAGED_TRANSPORT_TESTS.json"});if(roles.length!==98)throw Error("98 fixed roles");
  P.observed_member_pins={};P.outside_allowlist_diagnostics_preserved_in_archive=[];
  for(const d of M.diagnostics){const match=roles.filter(r=>d.path.endsWith("/"+r.suffix)||d.path===r.suffix);if(match.length>1)throw Error("Ambiguous diagnostic");
    if(match.length===1)P.observed_member_pins[match[0].role]=pinClean(d.original_member);
    else P.outside_allowlist_diagnostics_preserved_in_archive.push({path:d.path,pin:pinClean(d.original_member),reason:"Original pure-preflight empty stdout is outside the fixed selected transcript roles and remains in the preserved archive."});
  }
  P.original_metadata={run:copy(I.native_run.pin),jobs:copy(I.native_jobs.pin),artifacts:copy(I.native_artifacts.pin),activation:copy(I.native_activation.pin),stage:M.stage,source_run_head:M.head,published_decoded_job_log:copy(I.saved_decoded_log.pin),original_job_log_requests_by_root:1,archive_requests_by_author:0,upload_file_count:{value:648,evidence_line:"With the provided path, there will be 648 files uploaded",evidence:I.saved_decoded_log.pin,qualification:"Reported by the original upload step; the publisher verifies the exact non-directory count against the one original archive."}};
  P.scaffold_history={packet:copy(I.scaffold.packet.pin),script:copy(I.scaffold.controller.pin),plan:copy(I.scaffold.plan.pin),workflow:copy(I.scaffold.workflow.pin),qualification:"The original disabled unknown-outcome scaffold is preserved. This successor binds actual metadata only; no operational function is changed."};
  P.original_current_failure={source:M.per_source[2].source,module:M.per_source[2].module,compile_log:pinClean(diagnostic("/"+M.per_source[2].source+"/logs/01_"+M.per_source[2].module+"_compile.log").original_member),actual_native_processes:1,not_run_stages:copy(M.per_source[2].not_run_stages),qualification:"The original compile failure and rejected recovery sorryAx remain evidence only. No failed object can qualify for publication."};
  const planBody=J(P),planPin=H.pin(planBody);let controller=I.scaffold.controller.body;const controllerEdits=[];
  const replaceOnce=(before,after,label)=>{const at=controller.indexOf(before);if(at<0||controller.indexOf(before,at+1)>=0)throw Error("Controller unique "+label);controllerEdits.push({label,at,before,after});controller=controller.slice(0,at)+after+controller.slice(at+before.length);};
  const replLine=(name,value)=>{const before=controller.split("\n").find(x=>x.startsWith(name+"="));if(!before)throw Error(name);replaceOnce(before,name+"=json.loads("+JSON.stringify(JSON.stringify(value))+")",name);};
  replLine("PLAN_PIN",planPin);replLine("KNOWN_NATIVE_CODE",Object.fromEntries(Object.entries(P.native_controls).map(([k,v])=>[k,v.pin])));replLine("NATIVE_PROFILE",P.native_evidence_profile);
  const controllerPin=H.pin(controller);let workflow=I.scaffold.workflow.body;const workflowEdits=[];
  function wreplace(before,after,label){const at=workflow.indexOf(before);if(at<0||workflow.indexOf(before,at+1)>=0)throw Error("Workflow unique "+label);workflowEdits.push({label,at,before,after});workflow=workflow.slice(0,at)+after+workflow.slice(at+before.length);}
  const line=workflow.split("\n").find(x=>x.trim().startsWith("EXPECTED="));wreplace(line,line.slice(0,line.indexOf("EXPECTED="))+"EXPECTED="+JSON.stringify(controllerPin),"bootstrap exact script");
  wreplace("run: python3 -B publish_original_blobs.py "+I.scaffold.controller.pin.git_blob,"run: python3 -B publish_original_blobs.py "+controllerPin.git_blob,"run exact script argument");
  const workflowPin=H.pin(workflow),act=JSON.parse(I.scaffold.activation.body);
  Object.assign(act,{status:"DISABLED_TEMPLATE_ONLY_ACTUAL_QUEUE2_PARTIAL_REVIEW_PENDING",script:controllerPin,workflow:workflowPin,plan:planPin,original_artifact:copy(P.original_artifact)});
  const actBody=J(act),actPin=H.pin(actBody),stage=JSON.parse(I.scaffold.stage.body);
  stage.status="DISABLED_ACTUAL_PARTIAL_ORIGINAL_PUBLICATION_REVIEW_PENDING";
  for(const r of stage.stage_files)r.pin=r.path.endsWith("/PUBLISH.py")?controllerPin:r.path.endsWith("/PLAN.json")?planPin:workflowPin;
  stage.disabled_activation_template=actPin;stage.freeze_blockers=copy(P.freeze_required);stage.selected_original_run=M.run;stage.selected_original_artifact=copy(P.original_artifact);
  stage.qualification="Actual original evidence is bound, but this publisher has not acquired the archive, posted a blob or activated. Root must separately review and freeze the exact tuple, then add only ACTIVATE on its actual sole parent.";
  const stageBody=J(stage);
  return{plan:{body:planBody,pin:planPin},controller:{body:controller,pin:controllerPin},workflow:{body:workflow,pin:workflowPin},activation:{body:actBody,pin:actPin},stage:{body:stageBody,pin:H.pin(stageBody)},controller_edits:controllerEdits,workflow_edits:workflowEdits,roles};
});
