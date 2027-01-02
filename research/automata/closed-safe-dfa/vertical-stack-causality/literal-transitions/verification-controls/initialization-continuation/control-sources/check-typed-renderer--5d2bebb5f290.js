function typedLiteralContinuation(p,H) {
 const j=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
 const m=JSON.parse(p.manifest),c=JSON.parse(p.catalog),providers=JSON.parse(p.providers);
 const cfg={stem:m.prefix.split("/").pop(),admission:m.root_binding_details.current_admission_schema,source:c.sources[0].source_identity.git_blob};
 const f=clone(m);f.status="ROOT_FROZEN_FOR_ONE_EXECUTION";f.review_evidence.current_distinct_control_review={status:"SYNTHETIC_STATIC_FIXTURE_NOT_ACTUAL_CONTROL"};f.review_evidence.Root_freeze_review={status:"SYNTHETIC_STATIC_FIXTURE_NOT_ACTUAL_FREEZE"};
 const run={id:909090901,run_attempt:1,status:"in_progress",event:"push",head_branch:"main",repository:{full_name:m.repository},path:m.workflow_path,head_sha:"a".repeat(40),workflow_id:909090903};
 const small={run,jobs:{total_count:1,jobs:[{id:909090902,run_id:run.id,status:"in_progress",name:m.workflow_job_name,head_sha:run.head_sha}]},probe:{id:909090904,expired:false,workflow_run:{id:run.id,head_sha:run.head_sha},name:cfg.stem+"-"+run.id+"-audit-probe"},context:{id:909090905,expired:false,workflow_run:{id:run.id,head_sha:run.head_sha},name:cfg.stem+"-"+run.id+"-initial-context-metadata"}};
 const x={prepared_manifest:m,manifest:f,manifest_utf8:j(f),manifest_identity:H(j(f)),catalog:c,catalog_utf8:p.catalog,providers,provider_catalog_utf8:p.providers,...clone(small)};
 const render=Function(p.renderer+";return renderOriginal196LiteralInitializationContinuationAuthority;")();
 const first=render(x,H),b=first.files[0];
 small.original_successes=first.files.map((file,i)=>({tool:"mcp__codex_apps__github_create_file",source_git_blob:file.binding.source.git_blob,arguments:{repository_full_name:m.repository,branch:"main",path:file.path,message:"SYNTHETIC STATIC FIXTURE ONLY",content:file.content_utf8},original_response:{isError:false,structuredContent:{commit_sha:(i===0?"b":"c").repeat(40)}},full_creation_commit:{sha:(i===0?"b":"c").repeat(40),parents:[{sha:(i===0?"d":"b").repeat(40)}],files:[{filename:file.path,status:"added",sha:file.content_identity.git_blob}]}}));
 x.original_successes=clone(small.original_successes);const output=render(x,H);
 const mutations=[
 ["wrong manifest bytes",q=>q.manifest_utf8+=" "],
 ["not frozen",q=>{q.manifest=clone(q.manifest);q.manifest.status=m.status;q.manifest_utf8=j(q.manifest);q.manifest_identity=H(q.manifest_utf8);}],
 ["undeclared freeze edit",q=>{q.manifest=clone(q.manifest);q.manifest.limits.threads=2;q.manifest_utf8=j(q.manifest);q.manifest_identity=H(q.manifest_utf8);}],
 ["string run id",q=>q.run.id="909090901"],["string attempt",q=>q.run.run_attempt="1"],["second attempt",q=>q.run.run_attempt=2],["wrong event",q=>q.run.event="workflow_dispatch"],["wrong branch",q=>q.run.head_branch="other"],["wrong repository",q=>q.run.repository.full_name="other/repository"],["wrong workflow",q=>q.run.path+="x"],["completed run",q=>q.run.status="completed"],["two jobs",q=>q.jobs.total_count=2],["wrong job head",q=>q.jobs.jobs[0].head_sha="d".repeat(40)],["wrong job name",q=>q.jobs.jobs[0].name+="x"],["wrong job run",q=>q.jobs.jobs[0].run_id++],["string job id",q=>q.jobs.jobs[0].id="909090902"],["expired probe",q=>q.probe.expired=true],["wrong probe run",q=>q.probe.workflow_run.id++],["wrong context head",q=>q.context.workflow_run.head_sha="d".repeat(40)],["wrong context name",q=>q.context.name+="x"],
 ["catalog object differs",q=>q.catalog={...q.catalog,source_count:3}],["provider object differs",q=>q.providers={...q.providers,count:21}],
 ["missing original success",q=>q.original_successes=[]],["duplicate success",q=>q.original_successes.push(clone(q.original_successes[0]))],["wrong supported tool",q=>q.original_successes[0].tool="unsupported"],["old consumed source",q=>q.original_successes[0].source_git_blob="f3a427d6ce67df47a97ba017262a57f2b4ae0703"],["SHA argument",q=>q.original_successes[0].arguments.sha="d".repeat(40)],["wrong created path",q=>q.original_successes[0].arguments.path+="x"],["wrong created text",q=>q.original_successes[0].arguments.content+=" "],["failed original response",q=>q.original_successes[0].original_response.isError=true],["extra success field",q=>q.original_successes[0].original_response.structuredContent.extra=true],["short creation commit",q=>q.original_successes[0].original_response.structuredContent.commit_sha="bbbb"],["two creation parents",q=>q.original_successes[0].full_creation_commit.parents.push({sha:"d".repeat(40)})],["modified binding",q=>q.original_successes[0].full_creation_commit.files[0].status="modified"],["extra creation file",q=>q.original_successes[0].full_creation_commit.files.push(clone(q.original_successes[0].full_creation_commit.files[0]))],["wrong binding Git",q=>q.original_successes[0].full_creation_commit.files[0].sha="d".repeat(40)],["string probe id",q=>q.probe.id="909090904"],["completed job",q=>q.jobs.jobs[0].status="completed"],["wrong context run",q=>q.context.workflow_run.id++],["wrong probe head",q=>q.probe.workflow_run.head_sha="d".repeat(40)]
 ];
 mutations.push(["one success only",q=>q.original_successes.pop()],["second uses old global path",q=>q.original_successes[1].arguments.path=m.zero_entry_continuation_policy.source_contracts[1].original_global_path]);
 const negatives=[];for(const[label,mutate]of mutations){const q={...x,...clone(small)};mutate(q);try{render(q,H);negatives.push({label,rejected:false});}catch(e){negatives.push({label,rejected:true,error:String(e.message)});}}
 const assertions=[
 ["geometry original BLOCKED status retained",output.files[1].binding.original_run_authority.status==="UNENTERED_BLOCKED"],
 ["geometry exact same-run FULL PASS plan",output.files[1].binding.direct_project_dependency_plan[0].kind==="PLANNED_EARLIER_FRESH_TARGET"&&output.files[1].binding.direct_project_dependency_plan[0].target_index===1&&output.files[1].binding.direct_project_dependency_plan[0].required_status==="REQUIRE_FULL_PASS"],
 ["two original global files preserved",output.files.every((file,i)=>file.binding.original_global_entry_path===m.zero_entry_continuation_policy.source_contracts[i].original_global_path&&file.path!==file.binding.original_global_entry_path)],
 ["each bounded binding below65536",output.files.every(file=>file.content_identity.bytes<=65536)],
 ["original31 keys retained",m.zero_entry_continuation_policy.source_contracts.every(c=>Object.keys(JSON.parse(c.original_binding_full_utf8)).length===31)],
 ["both full dependency plans exact",output.files.every((file,i)=>JSON.stringify(file.binding.direct_project_dependency_plan)===JSON.stringify(m.zero_entry_continuation_policy.source_contracts[i].current_dependency_plan))],
 ["original failure status preserved",output.files[0].binding.original_run_authority.status==="UNENTERED_INFRASTRUCTURE_STOP"],
 ["original run retained and distinct",output.files[0].binding.original_run_authority.run_id==="53236064240"&&output.files[0].binding.run_id!=="53236064240"],
 ["zero-entry adoption bound",JSON.stringify(output.admission.zero_entry_adoption)===JSON.stringify(m.zero_entry_continuation_policy.pins.adoption)],
 ["nonrecursive single entry",output.files[0].binding.recursive_continuation===false&&output.files[0].binding.maximum_total_selected_source_native_entries===1],
 ["two continuation files",output.files.length===2],
 ["exact36 binding keys each",output.files.every(f=>Object.keys(f.binding).length===36)],
 ["exact8 admission keys",Object.keys(output.admission).length===8],
 ["string run and numeric attempt",typeof output.files[0].binding.run_id==="string"&&output.files[0].binding.run_attempt===1&&typeof output.admission.run_id==="string"&&output.admission.run_attempt===1],
 ["support copied Output",output.files[0].binding.direct_project_dependency_plan.length===1&&output.files[0].binding.direct_project_dependency_plan[0].kind==="COPIED_EXACT_PROVIDER"],
 ["continuation path only",output.files[0].path===m.global_continuation_entry_prefix+"/"+cfg.source+".json"],
 ["dedicated delimiters",output.raw_admission.startsWith("<!-- "+cfg.admission+" -->\n")&&output.raw_admission.endsWith("\n<!-- /"+cfg.admission+" -->")],
 ["two supported successes",output.admission.entries.length===2&&output.admission.entries.every(e=>e.request.sha_argument_supplied===false)],
 ["zero side effects",output.repository_mutations_performed===0&&output.native_processes_performed===0],
 ["42 typed rejections",negatives.length===42&&negatives.every(v=>v.rejected)]
 ].map(([label,pass])=>({label,pass}));
 return{schema:"LITERAL_TWO_CONTINUATION_TYPED_STATIC_FIXTURE_V1",qualification:"Synthetic static data only; no actual source claim, admission, activation, original success, runtime or ref action.",base_inputs:{prepared_manifest:H(p.manifest),catalog:H(p.catalog),providers:H(p.providers),renderer:H(p.renderer)},freeze_overlay:{status:f.status,current_distinct_control_review:f.review_evidence.current_distinct_control_review,Root_freeze_review:f.review_evidence.Root_freeze_review},supplemental_input:small,expected_output:output,negative_cases:negatives,assertions,failures:[...negatives.filter(v=>!v.rejected),...assertions.filter(v=>!v.pass)]};
}
