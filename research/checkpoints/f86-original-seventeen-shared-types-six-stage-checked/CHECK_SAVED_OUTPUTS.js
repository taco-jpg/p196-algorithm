function verifySharedTypesChecked(files,H) {
 const J=p=>JSON.parse(files[p]),same=(a,b)=>H.canon(a)===H.canon(b),records=[];
 const C=(name,passed,detail=null)=>records.push({name,passed:!!passed,detail});
 const pin=p=>H.fingerprint(files[p]);
 const D=x=>{const s=String(x);if(!/^\d+(\.\d+)?$/.test(s))throw Error("decimal");const[a,b=""]=s.split(".");return BigInt(a)*10n**18n+BigInt(b.padEnd(18,"0"));};
 const r=J("LEAN_VERIFICATION.json"),root=J("ROOT_CLOSED_RESULT_REVIEW.json"),auth=J("PRELAUNCH_AUTHORITY.json"),pub=J("PRELAUNCH_PUBLICATION.json"),inp=J("INPUT_BINDINGS.json"),enc=J("OBJECT_ENCODING.json");
 C("actual_six_pass",r.status==="PASS_BOTH_COMPONENTS_SIX_STAGES"&&r.stages.length===6&&r.native_processes_started===6&&r.native_launch_attempts===6);
 C("root_closed_session",root.status==="PASS_ROOT_CLOSED_SIX_STAGE_RESULT_REVIEW"&&root.session===38901&&root.exit_code===0);
 C("actual_prelaunch",pub.commit===root.prelaunch&&pub.commit==="0bc3d6824a34405d8e4e5b3b6a2b16efb47c8346"&&same(pub,r.prelaunch_publication));
 C("current_source_and_readback",r.source_commit===root.source_commit&&r.source_commit==="d10027d6c106be2646a6a5934303f95b494e38ad"&&r.source_readback==="12ac977d768c0ad2f34b9f0020ff9ea6a96534c3");
 C("current_claim_fence3",auth.agent===468&&auth.fence===3&&auth.task.fence===3&&auth.task.taskId==="p196-f86-original17-two-checked-exit-successors-full153");
 C("acyclic_authority",auth.approved_preparation_commit===pub.approved_preparation_commit&&auth.approved_preparation_commit==="c4c793aaf687068773158f39b0059cc3d43606f6"&&auth.approved_preparation_commit!==pub.commit&&!Object.hasOwn(auth,"prelaunch_commit"));
 for(const [field,path]of Object.entries({runner:"verify_six_stages.py",inputs:"INPUT_BINDINGS.json",authority:"PRELAUNCH_AUTHORITY.json",history:"PRIOR_ATTEMPT_HISTORY.json",source_publication:"SOURCE_PUBLICATION_BINDINGS.json",source_readback_body:"SOURCE_READBACK.json",genuine_review:"CURRENT_GENUINE_REVIEW.json"}))C("actual_descriptor_pin:"+field,same(pub[field],pin(path)));
 C("root_same_objects",same(root.objects,r.generated_objects));
 C("input_scope",inp.objects.length===228&&inp.runtime_and_standard.filter(x=>x.kind==="standard").length===1471&&inp.runtime_and_standard.filter(x=>x.kind==="runtime").length===5);
 C("original_boundary",inp.original_binders===17&&inp.original_premises===14&&inp.conclusion_implications===5&&inp.new_premises===0&&root.full_17_14_five_boundary_retained===true);
 C("historical_statuses_separate",r.canonical_pool_admission===false&&root.canonical_admission===false&&r.P196==="UNDECIDED"&&r.whole5145_runtime_equivalence_claimed===false);
 C("no_parent_reexecution",r.accepted_parent_stages_rerun===0&&root.accepted_parent_stages_rerun===0);
 const stages=["compile","official_replay","literal_audit","compile","official_replay","literal_audit"];
 const resources={affinity:[1],cpu:[60,60],file_bytes:[67108864,67108864],memory:[8589934592,8589934592],stack:[67108864,67108864]};
 for(let i=0;i<6;i++){
  const s=r.stages[i],q=root.stages[i];
  C("stage:"+i+":status",s.stage===stages[i]&&s.returncode===0&&s.timed_out===false&&s.input_postcheck_completed===true);
  C("stage:"+i+":saved_log",same(pin("logs/"+s.log),s.log_binding));
  C("stage:"+i+":saved_resource",same(pin("resources/"+s.resource_file),s.resource_binding)&&same(J("resources/"+s.resource_file),resources)&&same(s.resources,resources));
  C("stage:"+i+":object",same(s.object,r.generated_objects[s.module]));
  C("stage:"+i+":root_join",q.label===s.label&&q.seconds===s.seconds&&same(q.log_binding,s.log_binding)&&same(q.query_reports,s.query_reports));
  C("stage:"+i+":postchecks",s.input_postcheck.exact===true&&s.input_postcheck.input_objects===228&&s.input_postcheck.standard_objects===1471&&s.input_postcheck.runtime_components===5&&s.input_postcheck.source_files===4&&s.input_postcheck.actual_object_paths===(i<3?229:230));
  C("stage:"+i+":actual_wall_and_cpu",D(s.launch_seconds)+D(s.wait_seconds)<=D("60")&&s.child_cpu_delta.user_seconds>=0&&s.child_cpu_delta.system_seconds>=0&&s.child_cpu_delta.user_seconds+s.child_cpu_delta.system_seconds<=60);
  C("stage:"+i+":no_timeout_cleanup",s.timeout_cleanup_seconds===null&&s.phase_timestamps.timeout_cleanup_start===null&&s.phase_timestamps.timeout_cleanup_end===null);
  C("stage:"+i+":lease_valid",s.phase_timestamps.stage_end.unix_ns/1000000<auth.task.expiresAt);
  if(s.stage==="official_replay")C("stage:"+i+":empty_replay",files["logs/"+s.log]===""&&s.query_reports.length===0);
  else C("stage:"+i+":axioms",s.query_reports.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)))&&!files["logs/"+s.log].includes("sorryAx"));
 }
 for(const[role,x]of Object.entries(r.sources)){
  C("source:"+role,same(pin("source/"+x.relative_path),x.binding)&&same(x,inp.sources[role]));
  C("source_authority:"+role,x.source_commit===r.source_commit&&x.source_root===r.source_root&&x.source_readback===r.source_readback);
 }
 C("two_completed_objects",enc.objects.length===2&&Object.keys(r.generated_objects).length===2);
 for(const x of enc.objects){
  C("object_raw:"+x.module,same(x.raw,r.generated_objects[x.module])&&x.roundtrip_exact===true&&x.actual_object_after_encoding_unchanged===true);
  let b64="";for(const p of x.parts){C("object_part:"+p.path,same(pin(p.path),{bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob_sha1,mode:p.mode}));b64+=files[p.path];}
  C("object_complete_carrier:"+x.module,same(H.fingerprint(b64),x.base64)&&x.parts_join==="exact concatenation, no whitespace removal");
 }
 C("exact_current_cost",D(r.current_charge_seconds)===D("195.458426039")&&D(r.prior_consumed_seconds)===D("792.242640543997596"));
 C("exact_all_attempts",D(r.all_attempts_seconds)===D(r.prior_consumed_seconds)+D(r.current_charge_seconds)&&r.all_attempts_seconds==="987.701066582997596");
 C("exact_remaining",D(r.remaining_seconds)+D(r.all_attempts_seconds)===D("1200")&&r.remaining_seconds==="212.298933417002404");
 C("stage_and_control_charge",r.stages.reduce((a,s)=>a+D(s.seconds),0n)+D(r.nonstage_control_seconds)<=D(r.current_charge_seconds),{scope:"nonstage_control_seconds is recorded before the final update_charge calls; the final current_charge_seconds includes the later accounting tail."});
 C("root_cost_join",root.current_charge_seconds===r.current_charge_seconds&&root.all_attempts_seconds===r.all_attempts_seconds&&root.remaining_seconds===r.remaining_seconds);
 const audit=r.stages[5].query_reports;
 C("literal_iff_no_axioms",audit.find(x=>x.name.endsWith(".full_quantified_exact_iff")).axioms.length===0);
 C("witness_iffs_no_axioms",r.stages[2].query_reports.filter(x=>x.name.endsWith("_exact_iff")).length===2&&r.stages[2].query_reports.filter(x=>x.name.endsWith("_exact_iff")).every(x=>x.axioms.length===0));
 return {schema:1,status:records.every(x=>x.passed)?"PASS_SAVED_CHECKED_OUTPUT_BINDINGS":"FAIL",checks:records.length,failed:records.filter(x=>!x.passed).length,records,new_native_executions:0,old_suites_rerun:0,original_provider_calls:0,scope:"Saved current six-stage evidence and object carrier joins only; no independent mathematical or canonical pool admission."};
}
return verifySharedTypesChecked;
