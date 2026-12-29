async function prepareHttp429ReviewedControls(){
const H=eval("(function(){"+load("root198_hash_helpers_code")+"})()"),json=x=>JSON.stringify(x,null,2)+"\n",key="root797_http429_reviewed_preparation";
if(load(key+"_published"))return load(key+"_published");
if(load(key+"_candidate"))throw Error("Resume existing preparation candidate");
if(!load(key+"_prepared")){
 const candidates=load("root797_http429_transport_candidates"),peer=load("root797_http429_current_peer_main"),peerRaw=load("root797_http429_current_peer_main_raw"),peerPin=H.fingerprint(peerRaw),pd=load("root797_http429_current_peer_descriptor"),files={},allChecks=[];
 const check=(name,p)=>{allChecks.push({name,pass:!!p});if(!p)throw Error(name);};
 check("joint independent current177/14",peer.reviewer==="/root/audit_existing"&&peer.author==="/root"&&peer.current_comparisons===177&&peer.passed===177&&peer.failed===0&&peer.assessments===14);
 check("complete54 current peer bodies retained",load("root797_http429_current_peer_root_body_checks").length===54&&load("root797_http429_current_peer_root_body_checks").every(x=>x.pass));
 check("joint descriptor binds main",pd.main.git_blob_sha1===peerPin.git_blob_sha1&&pd.main.bytes===peerPin.bytes&&pd.main.sha256===peerPin.sha256);
 check("original237 complete failure durably closed once",load("root237_full_failure_publication").commit==="3017fa6f0254a959ec6eada6b067e5432a9e73e0"&&load("root516_current_prior_accounting").unique_native237_failed_reconciliation.counted_once===true);
 const dirs=[];
 for(const oldScope of ["237","240diag1"]){
  const scope=oldScope==="237"?"237t1":"240diag1",c=candidates[oldScope],base=load("root"+oldScope+"_control_descriptor"),cf=load("root"+oldScope+"_controller_files"),idx=load("root"+oldScope+"_control_member_index"),approval=peer.scopes[oldScope],start=allChecks.length;
  check(oldScope+" original full descriptor bound",H.fingerprint(load("root"+oldScope+"_control_descriptor_raw")).git_blob_sha1===approval.base_descriptor.git_blob_sha1);
  check(oldScope+" original genuine peer bound",H.fingerprint(load("root"+oldScope+"_control_peer_main_raw")).git_blob_sha1===approval.base_peer.git_blob_sha1);
  check(oldScope+" full retained member count",Object.keys(cf).length===idx.members.length);
  const current={...cf,...c.current},entries=[];
  for(const x of idx.members){
   const original=H.fingerprint(cf[x.path]);check(oldScope+" original whole member "+x.path,original.bytes===x.bytes&&original.sha256===x.sha256&&original.git_blob_sha1===x.git_blob_sha1);
   const now=c.current[x.path]!==undefined?H.fingerprint(current[x.path]):original;
   entries.push({path:x.path,...now,origin:c.current[x.path]!==undefined?{kind:"reviewed_transport_overlay",original_pin:original,current_peer:peerPin.git_blob_sha1}:{kind:"unchanged_baseline",original_origin:x.origin},proof_suites_repeated:false});
  }
  for(const [n,k]of [["HOSTED_RUNNER.py","runner"],["HOSTED_WORKFLOW.yml.txt","workflow"],["ACTIVATION.TEMPLATE.json","activation_template"],["INPUT_BINDINGS.json","inputs"]]){
   const p=H.fingerprint(current[n]),q=approval[k];check(oldScope+" exact current "+n,p.bytes===q.bytes&&p.sha256===q.sha256&&p.git_blob_sha1===q.git_blob_sha1);
   check(oldScope+" exact original preimage "+n,cf[n]===c.original[n]);
  }
  const act=JSON.parse(current["ACTIVATION.TEMPLATE.json"]),input=JSON.parse(current["INPUT_BINDINGS.json"]);
  check(oldScope+" disabled template with exact executables",act.enabled===false&&act.activation_id===null&&act.approved_runner_sha256===approval.runner.sha256&&act.approved_workflow_sha256===approval.workflow.sha256);
  check(oldScope+" template pin cascaded",input.pins.activation_template.git_blob_sha1===approval.activation_template.git_blob_sha1);
  const root=base.proposed_root||base.root,workflow=base.proposed_workflow||base.workflow_path;
  check(oldScope+" exact peer alias",approval.required_peer_alias===root+"/CURRENT_CONTROL_REVIEW.json");
  if(oldScope==="240diag1"){
   check("diagnostic actualfence3 and zero admission",act.required_fence===3&&act.required_task_id===load("root240diag1_claim").task.taskId&&load("root240diag1_claim").task.fence===3&&act.diagnostic_scope.cumulative_compile_seconds===120&&act.diagnostic_scope.default_replay_count===0&&act.diagnostic_scope.full_literal_audit_count===0&&act.diagnostic_scope.admitted_components===0);
   check("genuine baseline350/16 unchanged",approval.retained_baseline_authority.current_comparisons===350&&approval.retained_baseline_authority.assessments===16&&load("root240diag1_control_peer_root_body_checks").every(x=>x.pass));
   check("exact marker source and full original audit",H.fingerprint(current["source/OneEightLow111FourMiddleSuccessor.lean.txt"]).git_blob_sha1==="3bd4266476987d0fc840278b6d13752b6a06149e"&&H.fingerprint(current["source/OneEightLow111FourMiddleSuccessorAudit.lean.txt"]).git_blob_sha1==="fc750bfe4e75a970124aa9688e42231a51908825");
   for(const [p,b]of Object.entries(current))files[root+"/"+p]=b;
   for(const [p,b]of Object.entries(load("root240diag1_control_peer_files")))files[root+"/review_baseline350/"+p]=b;
   for(const [n,k]of [["PEER_DESCRIPTOR.json","descriptor"],["PEER_ORIGIN_INDEX.json","index"],["PEER_WHOLE_READBACK.json","readback"]])files[root+"/review_baseline350/"+n]=load("root240diag1_control_peer_"+k+"_raw");
  }else{
   check("genuine baseline1228/16 and Root203 retained",approval.retained_baseline_authority.current_comparisons===1228&&approval.retained_baseline_authority.assessments===16&&load("root237_current_peer_binding_checks").length===203&&load("root237_current_peer_binding_checks").every(x=>x.pass));
   for(const [p,b]of Object.entries(c.current))files[root+"/"+p]=b;
  }
  const memberIndex={schema:"p196-root797-current-transport-member-index-v1",scope,baseline_scope:oldScope,member_count:entries.length,members:entries,current_peer:peerPin,qualification:"Only four reviewed current bodies replace the exact baseline. Frozen author reports/deltas describe their historical preimage and are not revised or reused as current approvals."},indexRaw=json(memberIndex);
  files[root+"/CURRENT_MEMBER_INDEX.json"]=indexRaw;files[root+"/CURRENT_CONTROL_REVIEW.json"]=peerRaw;
  files[root+"/HISTORICAL_BASE_CONTROL_DESCRIPTOR.json"]=load("root"+oldScope+"_control_descriptor_raw");
  const descriptor={schema:"p196-root797-current-http429-reviewed-control-v1",status:"REVIEWED_PREPARED_DISABLED_FRESH_ROOT_AUTHORITY_REQUIRED",repository:"taco-jpg/p196-algorithm",scope,baseline_scope:oldScope,root,workflow_path:workflow,baseline_descriptor:approval.base_descriptor,baseline_peer:approval.base_peer,current_peer:peerPin,current_joint_descriptor:load("root797_http429_current_peer_descriptor_pin"),runner:approval.runner,workflow:approval.workflow,activation_template:approval.activation_template,input_bindings:approval.inputs,complete_member_origin_index:H.fingerprint(indexRaw),baseline_authority:approval.retained_baseline_authority,current_focused_comparisons:177,current_focused_assessments:14,provider_scope:oldScope==="237"?{selected:39,historical:55,parts:92,raw_bytes:88785968}:{selected:36,historical:52,parts:72,raw_bytes:81937768},diagnostic_scope:act.diagnostic_scope||null,required_fence:act.required_fence||null,actual_activation:null,operative_ledger:null,source_or_full_audit_changed:false,original237_failure_publication:load("root237_full_failure_publication").commit,known_lower_observation:load("root198_current_known_lower_bound"),exact_total:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED"};
  const descriptorRaw=json(descriptor);files[root+"/ROOT_CURRENT_CONTROL_DESCRIPTOR.json"]=descriptorRaw;
  const checks=allChecks.slice(start);files[root+"/ROOT_CURRENT_TRANSPORT_BINDINGS.json"]=json({schema:"p196-root797-current-transport-bindings-v1",scope,checks,current_peer:peerPin,proof_suite_reruns:0,baseline_observations_retained:true});
  store("root"+scope+"_pre_transport_control_descriptor",base);store("root"+scope+"_pre_transport_controller_files",cf);store("root"+scope+"_controller_files",current);store("root"+scope+"_control_descriptor",descriptor);store("root"+scope+"_current_control_descriptor_raw",descriptorRaw);store("root"+scope+"_current_control_member_index",memberIndex);store("root"+scope+"_current_control_review_raw",peerRaw);store("root"+scope+"_current_peer_binding_checks",checks);
  dirs.push({scope,root,workflow,member_count:entries.length,checks:checks.length,descriptor:H.fingerprint(descriptorRaw),current_peer:peerPin});
 }
 const pr="research/checkpoints/root797-http429-transport01/review";
 for(const [p,b]of Object.entries(load("root797_http429_current_peer_carrier").files))files[pr+"/"+p]=b;
 for(const[n,k]of [["PEER_DESCRIPTOR.json","descriptor"],["PEER_ORIGIN_INDEX.json","index"],["PEER_WHOLE_READBACK.json","readback"]])files[pr+"/"+n]=load("root797_http429_current_peer_"+k+"_raw");
 files[pr+"/ROOT_PEER_WHOLE_BINDINGS.json"]=json(load("root797_http429_current_peer_root_body_checks"));
 files[pr+"/ROOT_CURRENT_PREPARATION.json"]=json({schema:"p196-root797-joint-http429-review-preparation-v1",scopes:dirs,checks:allChecks,current_peer:peerPin,actual_native_invocations:0,proof_suites_repeated:0});
 const cp=load("root516_current_checkpoint");for(const x of dirs)cp["current_reviewed"+x.scope]={status:"GENUINE_CURRENT_TRANSPORT_REVIEW_PREPARED",...x,publication:"SELF_AT_PUBLICATION",native_activation:null};cp.coordination_cursor=load("root198_serotine_cursor");store("root516_current_checkpoint",cp);
 files["research/checkpoints/root516-current/CHECKPOINT.json"]=json(cp);files["research/checkpoints/root797-runtime-recovery2/PREPARE_HTTP429_CONTROLS.js"]=load("root797_prepare_http429_reviewed_controls_code")+"\n";
 store(key+"_prepared",{files,dirs,checks:allChecks});
}
const p=load(key+"_prepared"),pub=await eval("("+load("root797_publish_reviewed_files_recovered_code")+")")(key,p.files,"p196: preserve genuine current HTTP429 controls and fence3 diagnostic preparation");
for(const x of p.dirs)store("root"+x.scope+"_reviewed_preparation_published",pub);
const cp=load("root516_current_checkpoint");for(const x of p.dirs)cp["current_reviewed"+x.scope].publication=pub.commit;store("root516_current_checkpoint",cp);
return{...pub,scopes:p.dirs.map(x=>({scope:x.scope,members:x.member_count,checks:x.checks})),checks:p.checks.length};
}
