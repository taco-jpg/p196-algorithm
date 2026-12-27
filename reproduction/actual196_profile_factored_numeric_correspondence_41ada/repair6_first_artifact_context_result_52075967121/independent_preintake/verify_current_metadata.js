function verifyArtifactContextActualPreintake(input) {
 const files=input.files, checks=[];
 const get=p=>files[p].value||JSON.parse(files[p].raw);
 const eq=(id,a,b)=>{checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b),actual:a,expected:b});};
 const ok=(id,p,detail)=>{checks.push({id,pass:!!p,detail});};
 const q=get("preintake_request.json"), run=get("run_metadata.json"), jobs=get("jobs_metadata.json"), job=jobs.jobs[0], artifacts=get("artifact_metadata.json"), c=get("current_contract.json"), b=get("binding_template.json"), old=get("parser_contract_before_context_repair.json"), correction=get("historical_template_correction.json"), peer=get("current_source_independent_review.json"), commit=get("candidate_commit.json"), actual=q.actual;
 eq("request/pin",files["preintake_request.json"].pin,{bytes:7117,sha256:"c583296e98fa5cded5efdfdf7f1393aa69b13718f026eae554786f5a2a5a611a",git_blob:"955211b4aba487d9aa966b878ad80de9ecb75751"});
 eq("request/field_count",Object.keys(q.required_fields).length,25);
 const tree=get("scoped_tree.json").tree.filter(x=>x.type==="blob"); eq("inputs/scoped_paths",tree.length,12);
 for(const r of input.rows){const a=tree.find(x=>x.path===r.path);eq("input/"+r.path+"/tree",a?{sha:a.sha,size:a.size,mode:a.mode}:null,{sha:r.git_blob,size:r.bytes,mode:"100644"});eq("input/"+r.path+"/raw", {sha:files[r.path].pin.git_blob,size:files[r.path].pin.bytes},{sha:r.git_blob,size:r.bytes});}
 for(const [id,a,e] of [
 ["source/candidate",commit.sha,"4e71ecb2e66d774729815b4fd9cbc30eee865b99"],
 ["source/parent",commit.parents.map(x=>x.sha),["107e6639845b3c798edf726b55abdec8711570c3"]],
 ["source/tree",commit.tree.sha,"48c4ee89c97991ecc400790f6cb6f00bd3321945"],
 ["source/provider_head",run.head_commit.id,commit.sha],["source/provider_tree",run.head_commit.tree_id,commit.tree.sha],
 ["source/current_review",peer.reviewed_commit,commit.parents[0].sha],
 ["source/review_status",peer.status,c.required_review_status],
 ["source/current_manifest",q.required_fields.source_manifest_sha256,peer.source_manifest_sha256],
 ["source/workflow_raw",files["candidate_workflow.yml"].pin.sha256,peer.workflow_sha256],
 ["source/workflow_bytes",files["candidate_workflow.yml"].pin.bytes,4366],
 ["source/current_contract",files["current_contract.json"].pin,q.current_contract],
 ["source/current_selection",files["selection.json"].pin,q.current_selection],
 ["source/current_parser",files["parse_compact_manifest.js"].pin,q.parser],
 ["source/current_helper",files["identity_helpers.js"].pin,{bytes:q.identity_callback.bytes,sha256:q.identity_callback.sha256,git_blob:q.identity_callback.git_blob}],
 ["source/contract_sha",files["current_contract.json"].pin.sha256,peer.contract_sha256],
 ["source/selection_sha",files["selection.json"].pin.sha256,peer.selection_sha256],
 ["source/parser_sha",files["parse_compact_manifest.js"].pin.sha256,peer.manifest_parser_sha256]
 ])eq(id,a,e);
 for(const [key,expected] of Object.entries({id:52075967121,head_sha:commit.sha,run_attempt:1,event:"push",status:"completed",conclusion:"success",head_branch:c.branch,path:c.workflow_path}))eq("run/"+key,run[key],expected);
 eq("run/repository",run.repository.full_name,"taco-jpg/p196-algorithm");eq("run/repository_id",run.repository.id,1417407400);
 eq("jobs/count",jobs.total_count,1);eq("jobs/length",jobs.jobs.length,1);
 for(const [key,expected] of Object.entries({id:161021316370,run_id:run.id,head_sha:commit.sha,run_attempt:1,status:"completed",conclusion:"success",head_branch:c.branch,name:"artifact-custody"}))eq("job/"+key,job[key],expected);
 ok("job/all_steps_terminal_success",job.steps.every(x=>x.status==="completed"&&x.conclusion==="success"),{observed_step_records:job.steps.length});
 const phases=["Acquire the one original archive and hash all bytes without ZIP inspection","Hold original raw bytes before any member selection","Verify the durable held container and its original-run binding","Select only frozen current members and publish immutable Git blobs","Emit compact custody-only manifest"];
 const positions=phases.map(name=>job.steps.findIndex(s=>s.name===name));ok("job/five_phase_metadata_order",positions.every((n,i)=>n>=0&&(i===0||n>positions[i-1])),positions);
 for(const [key,expected] of Object.entries({repository:run.repository.full_name,repository_id:run.repository.id,recovery_source_commit:commit.sha,reviewed_source_commit:commit.parents[0].sha,run_id:run.id,job_id:job.id,attempt:run.run_attempt,event:run.event,branch:run.head_branch,workflow_path:run.path,provider_run_status:run.status,provider_run_conclusion:run.conclusion,provider_job_status:job.status,provider_job_conclusion:job.conclusion}))eq("request/actual/"+key,actual[key],expected);
 eq("binding/template",b,q.binding_template);
 for(const [key,expected]of Object.entries({recovery_source_commit:commit.sha,reviewed_source_commit:commit.parents[0].sha,source_manifest_sha256:peer.source_manifest_sha256,recovery_run_id:run.id,recovery_job_id:job.id,recovery_attempt:1,contract:files["current_contract.json"].pin,selection:files["selection.json"].pin,raw_log:{bytes:null,sha256:null,git_blob:null},original_log_scope_closed:true,old_original_log_requests:1,old_original_log_decoder_invocations:0}))eq("binding/"+key,b[key],expected);
 eq("historical/template_old_pin",old.future_binding_template.contract,correction.retained_parser_contract_template);
 eq("historical/current_explicit_pin",correction.current_context_repair_contract,b.contract);
 ok("historical/template_is_distinct",JSON.stringify(old.future_binding_template.contract)!==JSON.stringify(b.contract));
 eq("historical/unchanged_parser",correction.parser_source_changed,false);eq("historical/unchanged_active_source",correction.active_source_changed,false);eq("historical/template_not_actual",correction.old_template_not_an_actual_binding,true);
 ok("binding/parser_external_contract",files["parse_compact_manifest.js"].raw.includes('samePin(cp, binding.contract) && samePin(sp, binding.selection)'));
 ok("binding/parser_whole_identity_precedes_json",files["parse_compact_manifest.js"].raw.indexOf('samePin(whole, binding.raw_log)')<files["parse_compact_manifest.js"].raw.indexOf('const contract = parseExact(contractRaw)'));
 eq("binding/whole_log_bound",old.maximum_whole_log_utf8_bytes,8388608);
 eq("binding/selection_bound",old.maximum_manifest_utf8_bytes,262144);
 eq("binding/old_scope_closed",c.closed_log_scope.request_permanently_closed,true);eq("binding/old_requests",c.closed_log_scope.tool_requests,1);eq("binding/old_raw",c.closed_log_scope.raw_bodies_returned,0);eq("binding/old_decoder",c.closed_log_scope.decoder_invocations,0);
 eq("request/log_limit",q.maximum_new_original_recovery_log_requests,1);eq("request/parser_limit",q.maximum_compact_parser_invocations,1);eq("request/archive_reacquisition",q.original_archive_reacquisitions_allowed,0);eq("request/old_decoder",q.old_stdout_decoder_calls_allowed,0);eq("request/raw_unknown",q.raw_log,null);eq("request/parser_unknown",q.parser_result,null);eq("request/math_pending",q.mathematical_acceptance,false);
 eq("artifacts/count",artifacts.total_count,2);eq("artifacts/length",artifacts.artifacts.length,2);
 for(const art of artifacts.artifacts){
  const expected=q.held_copy_metadata.find(x=>x.id===art.id);ok("artifacts/"+art.id+"/known",!!expected);
  for(const [key,field]of [["name","name"],["size_in_bytes","bytes"],["digest","digest"],["expired","expired"],["created_at","created_at"],["expires_at","expires_at"]])eq("artifacts/"+art.id+"/"+key,art[key],expected?.[field]);
  eq("artifacts/"+art.id+"/run",art.workflow_run.id,run.id);eq("artifacts/"+art.id+"/head",art.workflow_run.head_sha,commit.sha);eq("artifacts/"+art.id+"/branch",art.workflow_run.head_branch,c.branch);eq("artifacts/"+art.id+"/repository",art.workflow_run.repository_id,1417407400);
  ok("artifacts/"+art.id+"/retention_at_creation",Date.parse(art.expires_at)-Date.parse(art.created_at)>=29*86400000);
 }
 const held=artifacts.artifacts.find(x=>x.id===17962293789);eq("artifacts/held_name",held.name,c.held_copy.name_prefix+"-"+run.id+"-1");
 ok("artifacts/held_container_distinct_metadata",held.digest!==c.artifact.digest&&held.size_in_bytes>=c.artifact.size_in_bytes&&held.size_in_bytes<=c.artifact.size_in_bytes+c.bounds.held_container_overhead_bytes);
 const derived={status:"PASS_FACTORED_REPAIR6_CONTEXT_ARTIFACT_ACTUAL_PREINTAKE",recovery_source_commit:commit.sha,reviewed_source_commit:commit.parents[0].sha,recovery_run_id:run.id,recovery_job_id:job.id,recovery_attempt:run.run_attempt,source_manifest_sha256:peer.source_manifest_sha256,contract_sha256:files["current_contract.json"].pin.sha256,contract_bytes:files["current_contract.json"].pin.bytes,selection_sha256:files["selection.json"].pin.sha256,parser_sha256:files["parse_compact_manifest.js"].pin.sha256,parser_bytes:files["parse_compact_manifest.js"].pin.bytes,whole_log_limit_bytes:old.maximum_whole_log_utf8_bytes,current_source_review_commit:"d485eb33bc44990847c622acb6edf310540075f7",Root_source_adoption:"a370f140286bfa3ae8a57ad83f7de3203e1cc333",old_original_compile_log_scope_closed:c.closed_log_scope.request_permanently_closed,old_original_compile_log_requests:c.closed_log_scope.tool_requests,old_original_compile_raw_bodies:c.closed_log_scope.raw_bodies_returned,new_recovery_log_requests_before_intake:0,new_compact_parser_calls_before_intake:0,reviewer_original_requests:0,reviewer_parser_calls:0,proof_calls:0,source_only:true,full_kernel_acceptance:false};
 for(const[k,v]of Object.entries(q.required_fields))eq("consumer/"+k,derived[k],v);
 return {schema:"p196.independent.factored6.context_artifact.preintake_comparisons.v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),derived,retained_source_checks:547,retained_source_checks_replayed:0,reviewer_original_requests:0,reviewer_archive_requests:0,reviewer_parser_calls:0};
}
