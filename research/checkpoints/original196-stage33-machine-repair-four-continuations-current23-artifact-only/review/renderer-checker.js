function stage33MixedRendererChecks(base,renderer,hash){
 const clone=x=>JSON.parse(JSON.stringify(x)),checks=[],negatives=[];
 const ok=(name,p)=>checks.push({name,passed:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const input=clone(base),m=clone(base.prepared_manifest);
 m.status="ROOT_FROZEN_FOR_ONE_EXECUTION";
 m.review_evidence.current_distinct_control_review={fixture_only:true,identity:"NOT_AN_ACTUAL_REVIEW"};
 m.review_evidence.Root_freeze_review={fixture_only:true,identity:"NOT_AN_ACTUAL_FREEZE"};
 input.manifest=m;input.manifest_utf8=JSON.stringify(m,null,2)+"\n";input.manifest_identity=hash(input.manifest_utf8);
 input.run={id:90000000001,run_attempt:1,status:"in_progress",event:"push",head_branch:"main",repository:{full_name:m.repository},path:m.workflow_path,head_sha:"1".repeat(40),workflow_id:90000001};
 input.jobs={total_count:1,jobs:[{id:90000000002,run_id:input.run.id,status:"in_progress",name:m.workflow_job_name,head_sha:input.run.head_sha}]};
 const stem=m.prefix.split("/").pop();
 input.probe={id:90000000003,expired:false,name:stem+"-"+input.run.id+"-audit-probe",workflow_run:{id:input.run.id,head_sha:input.run.head_sha}};
 input.context={id:90000000004,expired:false,name:stem+"-"+input.run.id+"-initial-context-metadata",workflow_run:{id:input.run.id,head_sha:input.run.head_sha}};
 const first=renderer(input,hash);
 ok("five_inert_files",first.files.length===5);ok("no_admission_without_successes",first.admission===null&&first.raw_admission===null);
 first.files.forEach((f,i)=>{ok("binding_fields_"+i,Object.keys(f.binding).length===[31,36,36,36,36][i]);ok("binding_utf8_"+i,eq(hash(f.content_utf8),f.content_identity));ok("run_type_"+i,typeof f.binding.run_id==="string");ok("attempt_type_"+i,Number.isInteger(f.binding.run_attempt)&&f.binding.run_attempt===1);ok("separate_path_"+i,f.path===(i===0?m.global_source_entry_prefix:m.global_continuation_entry_prefix)+"/"+f.binding.source.git_blob+".json");ok("bounded_binding_"+i,f.content_identity.bytes<=65536);});
 input.original_successes=first.files.map((f,i)=>({tool:"mcp__codex_apps__github_create_file",source_git_blob:f.binding.source.git_blob,arguments:{repository_full_name:m.repository,branch:m.branch,path:f.path,message:"FIXTURE ONLY - no repository write",content:f.content_utf8},original_response:{isError:false,structuredContent:{commit_sha:String(i+2).repeat(40)}},full_creation_commit:{sha:String(i+2).repeat(40),parents:[{sha:"a".repeat(40)}],files:[{filename:f.path,status:"added",sha:f.content_identity.git_blob}]}}));
 const second=renderer(input,hash),begin=m.root_binding_details.admission_delimiters.begin,end=m.root_binding_details.admission_delimiters.end;
 ok("exact8admissionfields",Object.keys(second.admission).length===8);
 ok("admission_run_string",typeof second.admission.run_id==="string");
 ok("admission_attempt_number",second.admission.run_attempt===1);
 ok("admission_five_entries",second.admission.entries.length===5);
 ok("raw_already_wrapped_once",second.raw_admission.split(begin).length===2&&second.raw_admission.split(end).length===2&&second.raw_admission.startsWith(begin+"\n")&&second.raw_admission.endsWith("\n"+end));
 ok("no_code_fence",!second.raw_admission.includes("```"));
 ok("same_bindings_before_after_successes",eq(first.files,second.files));
 ok("no_effects",second.repository_mutations_performed===0&&second.native_processes_performed===0);
 const mutations=[
 ["wrong_manifest_bytes",x=>x.manifest_utf8+="\n"],
 ["wrong_catalog_bytes",x=>x.catalog_utf8+="\n"],
 ["wrong_provider_bytes",x=>x.provider_catalog_utf8+="\n"],
 ["not_frozen",x=>{x.manifest.status="PREPARED";x.manifest_utf8=JSON.stringify(x.manifest);x.manifest_identity=hash(x.manifest_utf8);}],
 ["numeric_run_string",x=>x.run.id=String(x.run.id)],
 ["workflow_id_string",x=>x.run.workflow_id=String(x.run.workflow_id)],
 ["boolean_attempt",x=>x.run.run_attempt=true],
 ["string_attempt",x=>x.run.run_attempt="1"],
 ["rerun_attempt2",x=>x.run.run_attempt=2],
 ["wrong_head_shape",x=>x.run.head_sha="x".repeat(40)],
 ["old_run_reused",x=>x.run.id=Number(m.zero_entry_continuation_policy.original_run_id)],
 ["wrong_event",x=>x.run.event="workflow_dispatch"],
 ["wrong_branch",x=>x.run.head_branch="other"],
 ["wrong_repository",x=>x.run.repository.full_name="other/repository"],
 ["wrong_workflow",x=>x.run.path=".github/workflows/other.yml"],
 ["second_job",x=>{x.jobs.total_count=2;x.jobs.jobs.push(clone(x.jobs.jobs[0]));}],
 ["job_id_string",x=>x.jobs.jobs[0].id=String(x.jobs.jobs[0].id)],
 ["job_wrong_run",x=>x.jobs.jobs[0].run_id++],
 ["job_wrong_name",x=>x.jobs.jobs[0].name+=" wrong"],
 ["job_wrong_head",x=>x.jobs.jobs[0].head_sha="b".repeat(40)],
 ["probe_expired",x=>x.probe.expired=true],
 ["context_wrong_run",x=>x.context.workflow_run.id++],
 ["artifact_old_namespace",x=>x.context.name="old-prefix"],
 ["missing_create_success",x=>x.original_successes.pop()],
 ["wrong_create_tool",x=>x.original_successes[0].tool="edit_file"],
 ["SHA_overwrite_argument",x=>x.original_successes[1].arguments.sha="a".repeat(40)],
 ["held_uses_old_global_path",x=>x.original_successes[1].arguments.path=m.global_source_entry_prefix+"/"+first.files[1].binding.source.git_blob+".json"],
 ["changed_content",x=>x.original_successes[2].arguments.content+="\n"],
 ["response_not_success",x=>x.original_successes[3].original_response.isError=true],
 ["response_wrong_shape",x=>x.original_successes[0].original_response.structuredContent={sha:"2".repeat(40)}],
 ["wrong_source_order",x=>x.original_successes.reverse()],
 ["commit_not_added",x=>x.original_successes[4].full_creation_commit.files[0].status="modified"],
 ["commit_extra_file",x=>x.original_successes[0].full_creation_commit.files.push({filename:"extra",status:"added",sha:"0".repeat(40)})],
 ["commit_wrong_blob",x=>x.original_successes[1].full_creation_commit.files[0].sha="0".repeat(40)],
 ["commit_wrong_parent_count",x=>x.original_successes[2].full_creation_commit.parents=[]]
 ];
 for(const [name,change] of mutations){const x=clone(input);change(x);let rejected=false,message=null;try{renderer(x,hash);}catch(e){rejected=true;message=String(e);}negatives.push({name,rejected,message});}
 return {schema:"P196_STAGE33_MIXED_RENDERER_TYPED_FIXTURES_V1",fixture_only:true,checks,count:checks.length,failed:checks.filter(x=>!x.passed),negative_count:negatives.length,all_negatives_rejected:negatives.every(x=>x.rejected),negatives,positive_render:{binding_field_counts:first.files.map(f=>Object.keys(f.binding).length),binding_bytes:first.files.map(f=>f.content_identity.bytes),admission_field_count:8,original_to_current_indices:[[2,2],[4,3],[5,4],[6,5]]},qualification:"Entirely synthetic metadata and pure JavaScript rendering. Fixture run/job/head/artifact/commit values are not actual authority; no repository or native action was performed."};
}
