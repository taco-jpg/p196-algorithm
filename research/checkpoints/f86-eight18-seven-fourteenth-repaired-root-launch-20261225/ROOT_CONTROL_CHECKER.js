function verifyFiveRootControls(I,H){
 const checks=[]; const canon=x=>{if(Array.isArray(x))return "["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x)};
 const check=(name,actual,expected)=>{const ok=canon(actual)===canon(expected);checks.push({name,passed:ok,actual,expected});return ok};
 const R=JSON.parse(I.review.content),P=JSON.parse(I.pins.content),Q=JSON.parse(I.requirements.content),F=JSON.parse(I.finalization.content),B=JSON.parse(I.nativeBinding.content);
 const rfp=H.fp(I.review.content);
 check("exact genuine current review bytes",rfp.bytes,425512);
 check("exact genuine current review SHA256",rfp.sha256,"dddcc17a5a4641fc0ac27693b37f7161c7956838a8b2c4cc9c7e4759faf5d8df");
 check("exact genuine current review Git SHA",rfp.git_blob_sha1,I.review.sha);
 check("review status",R.status,Q.required_approval_status);
 check("review schema",R.schema,1);
 check("exact candidate",R.candidate_commit,"73c0bfead61b02d44c4d7fcf568e43d5405b7e1b");
 check("actual candidate tree",I.candidate.tree.sha,R.candidate.tree);
 check("actual sole candidate parent",I.candidate.parents.map(x=>x.sha),[R.candidate.sole_parent]);
 check("exact47/5/5/15 scope",R.approved_scope,{accepted_inputs:47,new_modules:5,new_endpoints:5,native_stages:15});
 check("pins scope",P.new_scope,R.approved_scope);
 check("requirements scope",Q.scope,R.approved_scope);
 check("all resource bounds",P.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864});
 check("review resource bounds",R.approved_limits,P.limits);
 check("inactive candidate",P.enabled,false);
 check("review descriptor exact keys",Object.keys(P.control_review).sort(),["file","sha256"]);
 check("review descriptor filename",P.control_review.file,"INDEPENDENT_CONTROL_REVIEW.json");
 check("approved code map",R.approved_code_sha256,Q.approved_code_sha256);
 check("approved code count",Object.keys(R.approved_code_sha256).length,17);
 const immutable=Object.fromEntries(Object.entries(P.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json"));
 check("immutable approval exact keyset",Object.keys(R.approved_immutable_input_sha256).sort(),Object.keys(immutable).sort());
 check("immutable approval count",Object.keys(immutable).length,2495);
 for(const [p,h] of Object.entries(immutable)){check("immutable hash "+p,R.approved_immutable_input_sha256[p],h);check("well-formed immutable hash "+p,/^[0-9a-f]{64}$/.test(h),true);}
 for(const [p,h] of Object.entries(R.approved_code_sha256)){
  check("code pin "+p,P.files[p],h);
  const representative=I.codeRepresentatives[h],f=I.codeBodies[representative],fp=H.fp(f.content);
  check("complete code body SHA256 "+p,fp.sha256,h);
  check("complete code body Git "+p,fp.git_blob_sha1,f.sha);
 }
 for(const [name,f] of Object.entries(I.extraBodies)){
  check("complete extra body SHA256 "+name,H.fp(f.content).sha256,P.files[name]);
  check("complete extra body Git "+name,H.fp(f.content).git_blob_sha1,f.sha);
 }
 check("workflow approval",H.fp(I.workflow.content).sha256,R.approved_workflow_sha256);
 check("workflow exact current pin",R.approved_workflow_sha256,P.files["WORKFLOW.yml"]);
 check("workflow Git",H.fp(I.workflow.content).git_blob_sha1,I.workflow.sha);
 check("handoff approval",H.fp(I.extraBodies["ACCEPTED47_HANDOFF.json"].content).sha256,R.approved_input_handoff_sha256);
 check("operative closure exact",R.approved_operative_closure,P.closure);
 const accepted=JSON.parse(I.extraBodies["accepted_imports.json"].content);
 check("accepted imports count",accepted.imports.length,47);
 check("accepted imports unique",new Set(accepted.imports.map(x=>x.module)).size,47);
 check("targets count",P.targets.length,5);
 check("targets unique",new Set(P.targets.map(x=>x.module)).size,5);
 check("new versus accepted disjoint",P.targets.some(t=>accepted.imports.some(x=>x.module===t.module)),false);
 for(const [m,s] of Object.entries(P.source_authorities)){
  check("genuine current source reviewer "+m,s.review_commit,"bb9d2a047f0f15ec94fe71f1cf6447a0943adf7b");
  check("genuine current source candidate "+m,s.candidate_commit,"d9e136349acd69b5fe62822f8d880e8873009590");
  check("source receipt pin "+m,P.files[s.file],s.sha256);
  check("source full-type pin "+m,P.files[s.public_file],s.public_sha256);
  check("source receipt scope "+m,s.exact_source_scope,{new_modules:1,endpoints:1});
 }
 const c=I.controller.content,begin=c.indexOf(B.begin_marker),end=c.indexOf(B.end_marker,begin);
 check("native unit unique start",begin>=0&&c.indexOf(B.begin_marker,begin+1)<0,true);
 check("native unit end exists",end>begin,true);
 const nfp=H.fp(c.slice(begin,end));
 check("unchanged native unit bytes",nfp.bytes,3921);
 check("unchanged native unit SHA256",nfp.sha256,"cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 check("native binding scope",B.scope,R.approved_scope);
 check("native binding limits",B.limits,P.limits);
 check("strict first-push branch",I.workflow.content.includes("branches: ["+P.proposed_branch+"]"),true);
 check("first attempt guard",I.workflow.content.includes("github.run_attempt == 1"),true);
 check("cancel-in-progress false",I.workflow.content.includes("cancel-in-progress: false"),true);
 check("sealed projection caps",R.output_and_preservation.per_file_projection_limit,16777216);
 check("aggregate projection cap",R.output_and_preservation.aggregate_projection_limit,16777216);
 check("selected projection paths",R.output_and_preservation.expected_projected_members,33);
 check("old proof recompilation zero",R.output_and_preservation.old_proof_processes,0);
 check("no current native acceptance",R.native_acceptance,false);
 check("exact finalization contract",R.finalization_contract,F);
 check("independent report success",R.independent_static_verification.status,"PASS");
 check("independent report failures",R.independent_static_verification.failed,0);
 check("independent check count",R.independent_static_verification.check_count,18232);
 check("author exact report success",R.author_data_reproduction.whole_report_exact,true);
 check("author check count",R.author_data_reproduction.check_count,9961);
 const claim=JSON.parse(I.extraBodies["ACTUAL_NATIVE_CLAIM.json"].content).task,live=I.liveLease.task;
 check("actual dedicated task",claim.taskId,"p196-r64-eight18-seven-fourteenth-repaired-native-47-5-5");
 check("snapshot actual fence",claim.fence,1);
 check("live actual task",live.taskId,claim.taskId);
 check("live owner",live.agentNumber,64);check("live owner account",live.owner,"bowen");check("live fence",live.fence,1);check("live active",live.status,"active");
 check("live renewal lease",live.expiresAt>live.updatedAt,true);
 check("unused native route",I.unusedRoute.error_code,"NOT_FOUND");
 check("unused native route actual404",String(I.unusedRoute.error).includes("GitHub API error 404:"),true);
 const routes=[];
 for(const row of I.workflowListing){
  const reused=I.priorRoutes.records.find(x=>x.path===row.path&&x.git_blob_sha1===row.sha);
  let route;
  if(reused) route={path:row.path,git_blob_sha1:row.sha,push:reused.push,branches:reused.branches,complete_prior_body_reuse:true};
  else{
   const body=I.freshRoutes[row.path];check("fresh inherited workflow Git "+row.path,H.fp(body.content).git_blob_sha1,row.sha);
   const m=body.content.match(/(?:^|\n)on:\n  push:\n    branches: \[([^\]]+)\]/);
   check("fresh inherited workflow explicit route "+row.path,!!m,true);
   route={path:row.path,git_blob_sha1:row.sha,push:true,branches:m?m[1].split(",").map(x=>x.trim().replace(/^['"]|['"]$/g,"")):[],complete_fresh_body:true};
  }
  check("route has no wildcard ambiguity "+row.path,route.branches.every(x=>!/[!*?{}[\]]/.test(x)),true);
  route.matches_new_branch=route.push&&route.branches.includes(P.proposed_branch);
  check("inherited route excludes new branch "+row.path,route.matches_new_branch,false);
  routes.push(route);
 }
 check("actual inherited workflow count",routes.length,103);
 check("proposed active workflow absent",I.workflowListing.some(x=>x.path===P.proposed_workflow),false);
 for(const [name,expected] of Object.entries(I.sidecarExpected)){
  const f=I.sidecar[name],fp=H.fp(f.content);
  check("review sidecar complete bytes "+name,fp.bytes,expected.bytes);
  check("review sidecar SHA256 "+name,fp.sha256,expected.sha256);
  check("review sidecar Git "+name,fp.git_blob_sha1,f.sha);
 }

 check("actual review raw commit",I.rawReviewCommit.sha,"99005eeb6609f1fc4f428118015f7fe8bfe13d93");
 check("actual review raw tree",I.rawReviewCommit.tree.sha,"beb3b07b8b7834d5b48a45faea3b98e5f5deba2f");
 check("actual review raw sole parent",I.rawReviewCommit.parents.map(x=>x.sha),["73c0bfead61b02d44c4d7fcf568e43d5405b7e1b"]);
 check("actual review exact one commit",I.rawReviewDelta.total_commits,1);
 check("actual review exact13 delta",I.rawReviewDelta.files.length,13);
 check("actual review packet untruncated",I.rawReviewTree.truncated,false);
 const reviewRoot="research/checkpoints/f86-eight18-seven-fourteenth-repaired-independent-control-review-20261225/";
 const reviewRows=I.rawReviewTree.tree.filter(x=>x.type==="blob");
 check("actual review exact13 bodies",reviewRows.length,13);
 for(const row of reviewRows){
  const delta=I.rawReviewDelta.files.find(x=>x.filename===reviewRoot+row.path);
  check("actual review mode "+row.path,row.mode,"100644");
  check("actual review addition "+row.path,delta?.status,"added");
  check("actual review Git "+row.path,delta?.sha,row.sha);
 }
 check("actual full approval size",reviewRows.find(x=>x.path==="INDEPENDENT_CONTROL_REVIEW.json")?.size,425512);
 check("actual full approval blob",reviewRows.find(x=>x.path==="INDEPENDENT_CONTROL_REVIEW.json")?.sha,I.review.sha);

 const out={schema:1,status:checks.every(x=>x.passed)?"PASS_ROOT_CURRENT_CONTROL_AUTHENTICATION":"FAIL_ROOT_CURRENT_CONTROL_AUTHENTICATION",candidate:R.candidate,review_commit:"99005eeb6609f1fc4f428118015f7fe8bfe13d93",review_binding:rfp,scope:R.approved_scope,checks,check_count:checks.length,failed:checks.filter(x=>!x.passed),inherited_routes:routes,native_execution:0,original_provider_calls:0,ref_mutations:0,qualification:"DATA-only authentication of the complete exact-current genuine control review and its bindings. Unchanged inherited workflow bodies reuse previous complete read authority only when their actual Git identity matches. Current native proof remains pending."};return out;
}
module.exports=verifyFiveRootControls;
