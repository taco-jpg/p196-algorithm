/* RECOVERY385_CURRENT_AUTHORITY */
const currentAuthority=authored(I.fixed.current_recovery_authority,"Exact final failed385 authority");
req(currentAuthority.schema==="p196-critical-ancestry3-recovery385-root-authority-v1"&&currentAuthority.state==="ROOT_REVIEWED_FAILED_385_CUSTODY_NO_NATIVE_ADMISSION","Final reviewed385 authority");
const failed385Execution={source_commit:p.source_commit,base_commit:p.base_commit,run_id:p.run_id,job_id:p.job_id,attempt:1,terminal_outcome:"FAILURE"};
same(failed385Execution,{source_commit:"afa7084c7d15263648989f1bfa33cac1fe71ca31",base_commit:"e80406cae33ab1d325c892db9ed9522a3578b4cd",run_id:52138890328,job_id:161222895195,attempt:1,terminal_outcome:"FAILURE"},"Literal failed385 execution");
same(currentAuthority.execution,failed385Execution,"Current authority exact execution");
same(p.artifact,{id:17987990899,bytes:1831189599,sha256:"56caf08088701e50303cf454bbbbafc1c66286c7aebc935aa51086164da951e0"},"Sole physical new385 primary");
same(currentAuthority.artifact,{...p.artifact,name:p.artifact_name},"Authority complete current primary");
req(p.payload_files===249&&p.regular_files===250&&spec.limits.parent_regular_files===250&&p.archive_prefix==="p196-critical-ancestry3-recovery382-evidence/"&&p.artifact_name==="critical-ancestry3-recovery382-52138890328-1","Exact failed385 payload scope");
U.assertIdentity(norm(currentAuthority.primary_binding_record),norm(p.primary_binding_record),"Current385 complete binding");
U.assertIdentity(norm(I.fixed.current_recovery_authority.record),norm(p.root_recovery_authority_record),"Current385 authority pin");
for(const key of ["host","spec","workflow","activation"])U.assertIdentity(norm(currentAuthority.producer[key]),norm(spec.current_parent_producer.sources[key]),"Failed385 producer "+key);
same(currentAuthority.native_original_records,spec.current_parent_producer.native_original_records,"Exact13 native failure originals");
same(currentAuthority.separate_original_records,spec.current_parent_producer.separate_original_records,"Exact2 separate failure originals");
req(Object.keys(currentAuthority.native_original_records).length===13&&Object.keys(currentAuthority.separate_original_records).length===2,"Literal13+2 original count");
req(currentAuthority.retained382_record.bytes===spec.retained382.artifact.bytes&&currentAuthority.retained382_record.sha256===spec.retained382.artifact.sha256&&currentAuthority.retained382_member==="original/current382-primary.zip"&&currentAuthority.retained382_endpoint_state==="CONSUMED_ONCE_CLOSED","Whole closed382 virtual");
U.assertIdentity(norm(currentAuthority.retained382_authority),norm(I.fixed.retained382_recovery_authority.record),"Separate retained382 authority");
U.assertIdentity(norm(currentAuthority.retained378_authority_record),norm(I.fixed.prior_failure_authority.record),"Separate retained378 authority");
same(currentAuthority.retained_historical_endpoints_closed,[17985147567,17982840804,17981385223],"Historical endpoints remain closed");
same(currentAuthority.previous_charged_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141},"Genuine old378 debit");
same(currentAuthority.current_charged_native_costs,{attempts:1,wall_seconds:17,cpu_seconds:3},"Current385 ceilings");
same(currentAuthority.charged_prior_native_costs,{attempts:2,wall_seconds:171,cpu_seconds:144},"Cumulative two-attempt debit");
same(scope.prior_native_costs,currentAuthority.charged_prior_native_costs,"Exact next native debit");
same(currentAuthority.native_group_caps,scope.native_group_caps,"Unchanged native caps");
same(currentAuthority.remaining_native_budget,{wall_seconds:1029,cpu_seconds:1056},"Finite remaining budget");
req(currentAuthority.new_proof_credit===0&&currentAuthority.new_project_object_credit===0&&currentAuthority.accepted_endpoint_count===306&&currentAuthority.native_admission===false,"No mathematical admission");
req(currentAuthority.current_primary_requests===0&&currentAuthority.current_primary_body_held===false&&currentAuthority.primary_binding_body_held===false&&currentAuthority.host_result_body_held===false,"Authority predates physical385 intake");
const co385=currentAuthority.originals;
const names385=["terminal_jobs","artifacts","source_marker","failure_marker","custody_marker","root_failure_review","independent_failure_review","attempt_result","first_compile_stage","first_compile_process","first_compile_stdout","first_compile_stderr","current_binding","foundation_copy"];
same(Object.keys(co385).sort(),names385.slice().sort(),"Fourteen complete failed385 originals");
const historical385Marker=(pair,name)=>{
 const body=code(pair,norm(pair.record).computed_git_blob,"Whole original385 "+name),rows=body.split(/\r?\n/).filter(x=>x.length>0);
 req(rows.length===1,"One original385 marker");
 const prefix=name+" ",line=rows[0].replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z[ \t]+/,"");
 req(line.startsWith(prefix),"Exact385 marker prefix");return U.parseLosslessJSON(line.slice(prefix.length)).value;
};
const cj385=text(co385.terminal_jobs,"Original385 terminal jobs"),ca385=text(co385.artifacts,"Original385 artifact metadata");
req(cj385.total_count===1&&cj385.jobs.length===1&&ca385.total_count===1&&ca385.artifacts.length===1,"Sole385 job and primary");
const j385=cj385.jobs[0],a385=ca385.artifacts[0];
req(j385.id===p.job_id&&j385.run_id===p.run_id&&j385.run_attempt===1&&j385.head_sha===p.source_commit&&j385.status==="completed"&&j385.conclusion==="failure","Genuine385 terminal identity");
req(a385.id===p.artifact.id&&a385.size_in_bytes===p.artifact.bytes&&a385.digest==="sha256:"+p.artifact.sha256&&a385.name===p.artifact_name&&a385.workflow_run.id===p.run_id&&a385.workflow_run.head_sha===p.source_commit,"Genuine385 artifact identity");
const cs385=historical385Marker(co385.source_marker,"ANCESTRY3_RECOVERY382_SOURCE"),cf385=historical385Marker(co385.failure_marker,"ANCESTRY3_RECOVERY382_HOST_FAILURE"),cc385=historical385Marker(co385.custody_marker,"ANCESTRY3_RECOVERY382_CUSTODY");
req(cs385.status==="EXACT_SOURCE_GATE_PASSED"&&cs385.source_commit===p.source_commit&&cs385.selected_files===27,"385 source preflight");
same(cf385,{message:"Ancestry3 native gate failed; present original stages remain retained",type:"RuntimeError"},"Original385 native failure");
req(cc385.status==="COMPLETE_OUTPUT_INVENTORY"&&cc385.files===249&&cc385.custody_errors===0&&cc385.unverified_files===0&&empty(cc385.fallback_upload_paths)&&cc385.whole_current382_verified===true&&cc385.exact_runtime_archive_verified===true&&cc385.native_acceptance===false,"Complete385 custody and R95");
U.assertIdentity(norm(cc385.binding_record),norm(p.primary_binding_record),"Original385 complete binding");
same(cc385.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Sole385 parent intake");
const at385=text(co385.attempt_result,"Original385 attempt"),pr385=text(co385.first_compile_process,"Original385 process"),st385=text(co385.first_compile_stage,"Original385 stage");
for(const [name,member]of [["attempt_result","attempt-result.json"],["first_compile_process","stages/01-compile/process-result.json"],["first_compile_stage","stage-results/01-compile.json"],["first_compile_stdout","stages/01-compile/stdout.bin"],["first_compile_stderr","stages/01-compile/stderr.bin"]])U.assertIdentity(norm(co385[name].record),norm(currentAuthority.native_original_records[member]),"385 exact raw original "+name);
for(const [name,member]of [["current_binding","receipts/current-component-binding.json"],["foundation_copy","receipts/foundation-copy.original.json"]]){code(co385[name],norm(co385[name].record).computed_git_blob,"Whole385 separate original "+name);U.assertIdentity(norm(co385[name].record),norm(currentAuthority.separate_original_records[member]),"385 separate raw join");}
req(at385.status==="FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"&&at385.last_started_stage==="01-compile"&&Object.keys(at385.accepted_fresh_modules).length===0&&Object.keys(at385.present_fresh_objects).length===0&&at385.completed_stage_records.length===1&&at385.completed_stage_records[0].status==="FAILED","Only failed first385 stage, no accepted object");
req(pr385.returncode===1&&pr385.timed_out===false&&pr385.stream_limit_exceeded===false&&st385.status==="FAILED"&&st385.process===null&&st385.context_after===null,"Genuine385 rejected process and stage");
const out385=code(co385.first_compile_stdout,norm(co385.first_compile_stdout.record).computed_git_blob,"Original385 stdout"),err385=code(co385.first_compile_stderr,norm(co385.first_compile_stderr.record).computed_git_blob,"Original385 stderr");
req(out385.includes(".lean:217:2: error: omega could not prove the goal:")&&out385.includes("sorryAx")&&err385==="","Failed private elaboration diagnostic preserved and rejected");
same(at385.prior_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141},"385 original inherited debit");
same(currentAuthority.measured_cost_lexemes,{wall_seconds:"16.754325733",measured_child_cpu_seconds:"2.8510519999999997"},"Exact385 measured tokens");
for(const [key,token,lo,hi]of [["current_wall_seconds","16.754325733",16,17],["current_measured_child_cpu_seconds","2.8510519999999997",2,3]]){
 const v=at385.native_costs[key];req(v&&v[U.NUMBER_TAG]==="decimal-or-exponent"&&v.source===token,"Lossless385 native token "+key);
 const parts=token.split(".");req(Number(parts[0])===lo&&/[1-9]/.test(parts[1])&&hi===lo+1,"Exact positive385 ceiling "+key);
}
const root385=authored(co385.root_failure_review,"Whole Root385 review"),peer385=authored(co385.independent_failure_review,"Whole independent385 review");
same(root385.execution,failed385Execution,"Root385 exact execution");same(peer385.execution,failed385Execution,"Peer385 exact execution");
for(const [name,field]of [["root_failure_review","root_failure_review_record"],["independent_failure_review","independent_failure_review_record"]]){U.assertIdentity(norm(co385[name].record),norm(currentAuthority[field]),"385 review authority pin");U.assertIdentity(norm(currentAuthority[field]),norm(p[field]),"385 parent review pin");}
req(root385.status==="GENUINE_FIRST_MODULE_OMEGA_FAILURE_NO_NEW_ADMISSION"&&root385.native_admission===false&&root385.new_endpoint_credit===0&&root385.accepted_endpoint_count===306,"Root385 rejected failed elaboration");
req(peer385.status==="INDEPENDENT_VALIDATED_ACTUAL385_FIRST_COMPILE_FAILURE_CUSTODY_ONLY_NO_NEW_ADMISSION"&&peer385.native_admission===false&&peer385.new_endpoint_credit===0&&peer385.accepted_endpoint_count_unchanged===306,"Independent385 rejected failed elaboration");
same(peer385.charged_cumulative_native_costs,scope.prior_native_costs,"Independent385 cumulative debit");
same(root385.costs.next_cumulative,scope.prior_native_costs,"Root385 cumulative debit");
/* END_RECOVERY385_CURRENT_AUTHORITY */
