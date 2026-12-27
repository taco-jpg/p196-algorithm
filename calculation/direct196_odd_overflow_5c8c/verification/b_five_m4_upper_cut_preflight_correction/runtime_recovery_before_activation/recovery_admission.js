function recoveryEvaluator(){return function(label){
 const C=load("IRecovery:guardConfig"),H=Function(load("IRecovery:Hfactory")+";return integrityHelpers();")(),checks=[],parsed={};
 const ck=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
 for(const key of ["main","reservation","namespace","head_runs","branch_runs","active_queued","active_in_progress","active_waiting","active_requested","active_pending"]){
  const r=load("IRecovery:guard:"+label+":"+key);ck(key+" ordinary complete response",!!r&&!r.response.isError);
  if(r&&!r.response.isError)parsed[key]=JSON.parse(r.response.structuredContent.content);
 }
 const ref=load("IRecovery:guard:"+label+":ref")?.response;
 ck("exact same reserved ref absent",ref?.isError===true&&JSON.stringify(ref.content).includes("GitHub API error 404:"));
 if(Object.keys(parsed).length!==10)return{label,checks,pass:false,remaining_failures:checks.filter(x=>!x.pass),pending_foreign:[]};
 const ev=load("IRecovery:static_evaluation"),man=load("IRecovery:manifest"),reviews=load("IRecovery:controlReviews");
 ck("complete immutable pre-reset source gate reused exactly",load("IRecovery:static_authority_verified")===true&&man.candidate===C.candidate&&man.tree===C.tree&&ev.pass===true&&ev.checks.length===62&&ev.checks.every(x=>x.pass));
 ck("same exact reviewed native candidate and scope",C.candidate==="226bd1d086c1b954cf9b4d6538ab0dd351860a93"&&C.tree==="931303b961961135df9a585bd46d8665e89ec235"&&C.manifest_sha256==="0340b518f519c14317f9a040b4ee3bc66d94daaaf033b7f875263e79ed119e21"&&C.policy_sha256==="ccdc83d729f7e6149dcf948ba1af0953354db94c19a09d8213a239b0bce9b4f7");
 ck("two exact independently completed control closures retained",reviews.length===2&&new Set(reviews.map(x=>x.reviewer)).size===2&&reviews.every(x=>x.candidate===C.candidate&&x.failed===0&&x.blocking_findings===0&&x.whole_body_exact&&x.actual_path_exact));
 const ag=load("IRecovery:agentsAt:"+parsed.main.commit.sha);
 ck("fresh current main instructions bound",typeof ag==="string"&&H.sha256(ag)==="183423111ab034891946a3fdf7341e303a36dc88c30ecb2d1d1fd6c9e9dd1b61"&&H.git(ag)==="bd0ce474163f7af4d4e9cbe860df49f4405a1616");
 ck("same actual reservation owner",parsed.reservation.id===8107834693&&parsed.reservation.user?.id===128518157&&parsed.reservation.user?.login==="sodium-qed");
 ck("whole selected candidate reservation",parsed.reservation.body===load("IRecovery:primary_frozen_body")&&[C.candidate,C.tree,C.branch,C.manifest_sha256].every(x=>parsed.reservation.body.includes(x)));
 ck("exact namespace remains wholly absent",Array.isArray(parsed.namespace)&&parsed.namespace.length===0);
 for(const key of ["head_runs","branch_runs"])ck(key+" complete zero",parsed[key].total_count===0&&parsed[key].workflow_runs.length===0);
 const wr=load("IRecovery:guard:"+label+":workflow")?.response;
 ck("new workflow still unregistered before its first observed push",C.new_workflow_path===true&&C.workflow_id===null&&wr?.isError===true&&JSON.stringify(wr.content).includes("GitHub API error 404:"));
 const pv=load("IRecovery:providerValidation:"+label);ck("twelve fresh original334 metadata checks",pv?.passed===12&&pv.failed===0&&pv.archive_requests===0&&pv.object_requests===0&&pv.log_requests===0);
 const cache=load("IRecovery:foreignCache"),foreign=[],pending=[];
 for(const status of ["queued","in_progress","waiting","requested","pending"]){
  const p=parsed["active_"+status];ck(status+" complete page",p.total_count===p.workflow_runs.length&&p.total_count<100);
  for(const run of p.workflow_runs){
   ck("run "+run.id+" exact status/repository",run.status===status&&run.repository?.full_name===C.R);
   ck("run "+run.id+" outside selected branch/head",run.head_sha!==C.candidate&&run.head_branch!==C.branch);
   const f=cache[run.head_sha+"|"+run.path],exact=!!f&&f.head===run.head_sha&&f.path===run.path&&typeof f.source==="string"&&H.sha256(f.source)===f.source_sha256&&H.git(f.source)===f.source_git;
   ck("run "+run.id+" exact immutable source",exact);
   let disjoint=false;
   if(exact&&typeof f.group==="string"&&(f.narrow_peer||f.scope)){
    if(f.group.includes("$"+"{{"))disjoint=typeof f.fixed_prefix==="string"&&f.fixed_prefix.length>0&&f.group===f.fixed_prefix+"$"+"{{ github.ref }}"&&C.groups.every(g=>!g.toLowerCase().startsWith(f.fixed_prefix.toLowerCase()));
    else disjoint=C.groups.every(g=>g.toLowerCase()!==f.group.toLowerCase());
   }
   ck("run "+run.id+" reviewed noncollision for all relevant ref values",disjoint);
   if(!exact||!disjoint)pending.push({run_id:run.id,head:run.head_sha,path:run.path});
   else foreign.push({run_id:run.id,status,head:run.head_sha,path:run.path,group:f.group,fixed_prefix:f.fixed_prefix||null,source_sha256:f.source_sha256,source_git:f.source_git,narrow_peer:f.narrow_peer||null,prior_scope:f.scope||null,generic_guard:f.generic_guard||"REJECT_UNCHANGED"});
  }
 }
 const result={label,status:"FRESH_RECOVERY_ADMISSION_SAME_FROZEN_NATIVE_SCOPE",checks,pass:checks.every(x=>x.pass),remaining_failures:checks.filter(x=>!x.pass),pending_foreign:pending,foreign,pre_reset_dispatch_count:"UNKNOWN",observed_post_reset_ref_run_effect:"NONE_IF_ALL_CURRENT_GUARDS_PASS",original_payload_acquisitions:0,original_log_requests:0,ref_mutations:0};
 store("IRecovery:evaluation:"+label,result);return result;
};}