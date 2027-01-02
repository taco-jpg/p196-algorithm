function checkH10KernelTypedAuthority(I,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const render=Function(I.renderer+";return renderH10KernelRepairOneAuthority;")();
 const prepared=JSON.parse(I.manifest),frozen=clone(prepared);
 frozen.status="ROOT_FROZEN_FOR_ONE_EXECUTION";
 frozen.review_evidence.current_distinct_control_review={status:"SYNTHETIC_FIXTURE_NO_AUTHORITY",identity:H("SYNTHETIC CONTROL\n"),checks:H("SYNTHETIC CHECKS\n")};
 frozen.review_evidence.Root_freeze_review={synthetic:true,authorization:false};
 const mt=JSON.stringify(frozen,null,2)+"\n",head="1".repeat(40),runId=910000001,jobId=910000002;
 const base={prepared_manifest:prepared,manifest:frozen,manifest_utf8:mt,manifest_identity:H(mt),catalog:JSON.parse(I.catalog),catalog_utf8:I.catalog,providers:JSON.parse(I.providers),provider_catalog_utf8:I.providers,
 run:{id:runId,run_attempt:1,status:"in_progress",event:"push",head_branch:"main",repository:{full_name:"taco-jpg/p196-algorithm"},path:frozen.workflow_path,head_sha:head,workflow_id:910000003},
 jobs:{total_count:1,jobs:[{id:jobId,run_id:runId,status:"in_progress",name:frozen.workflow_job_name,head_sha:head}]},
 probe:{id:910000004,expired:false,workflow_run:{id:runId,head_sha:head},name:"original196-h10-kernel-repair-one-source-current13-artifact-only-"+runId+"-audit-probe"},
 context:{id:910000005,expired:false,workflow_run:{id:runId,head_sha:head},name:"original196-h10-kernel-repair-one-source-current13-artifact-only-"+runId+"-initial-context-metadata"}};
 const output=render(base,H),file=output.files[0],commit="2".repeat(40);
 const success={tool:"mcp__codex_apps__github_create_file",source_git_blob:file.binding.source.git_blob,arguments:{repository_full_name:frozen.repository,branch:frozen.branch,path:file.path,message:"SYNTHETIC FIXTURE - NOT AN ACTUAL CREATE",content:file.content_utf8},original_response:{isError:false,structuredContent:{commit_sha:commit}},full_creation_commit:{sha:commit,parents:[{sha:"3".repeat(40)}],files:[{filename:file.path,status:"added",sha:file.content_identity.git_blob}]}};
 const admitted=clone(base);admitted.original_successes=[success];const final=render(admitted,H);
 const positives=[];const ok=(name,p)=>{positives.push({name,pass:!!p});if(!p)throw Error(name);};
 ok("one fresh file",output.files.length===1&&output.admission===null&&output.raw_admission===null);
 ok("exact31 binding keys",Object.keys(file.binding).length===31);
 ok("run string attempt number",file.binding.run_id===String(runId)&&file.binding.run_attempt===1&&typeof file.binding.run_attempt==="number");
 ok("exact fresh path",file.path===frozen.global_source_entry_prefix+"/7a6c51b38ea907c087e0b225400186ec61bffb79.json");
 ok("exact binding text/hash",eq(JSON.parse(file.content_utf8),file.binding)&&eq(H(file.content_utf8),file.content_identity));
 const copied=base.providers.compiled_proof_providers.find(p=>p.source.git_blob==="d4345497be977509ee01f9f9fad20ac249d169c5");
 ok("one exact copied dependency",eq(file.binding.direct_project_dependency_plan,[{kind:"COPIED_EXACT_PROVIDER",module:copied.module,source:copied.source,object:copied.object}]));
 ok("all22 audit names",eq(file.binding.ordered_audits,base.catalog.sources[0].exact_ordered_audit_names)&&file.binding.ordered_audits.length===22);
 ok("seven admission fields",Object.keys(final.admission).length===7&&final.admission.entries.length===1);
 ok("admission scalar types",typeof final.admission.run_id==="string"&&final.admission.run_attempt===1&&typeof final.admission.run_attempt==="number");
 ok("dedicated delimiter exact",final.raw_admission==="<!-- FFBA_ROOT_H10_KERNEL_REPAIR13_FIRST_ENTRY_ADMISSIONS_V1 -->\n"+JSON.stringify(final.admission,null,2)+"\n<!-- /FFBA_ROOT_H10_KERNEL_REPAIR13_FIRST_ENTRY_ADMISSIONS_V1 -->");
 ok("supported create only false SHA",final.admission.entries[0].request.sha_argument_supplied===false&&final.admission.entries[0].response.commit_sha===commit);
 ok("zero mutation/native",final.repository_mutations_performed===0&&final.native_processes_performed===0);
 const refresh=x=>{x.manifest_utf8=JSON.stringify(x.manifest,null,2)+"\n";x.manifest_identity=H(x.manifest_utf8);};
 const negativeDefinitions=[
 ["manifest byte drift",x=>x.manifest_utf8+=" "],
 ["manifest hash drift",x=>x.manifest_identity.git_blob="0".repeat(40)],
 ["parsed manifest drift",x=>x.manifest.prefix+="x"],
 ["unfrozen status",x=>{x.manifest.status="PREPARED";refresh(x);}],
 ["unauthorized fourth freeze change",x=>{x.manifest.limits.threads=2;refresh(x);}],
 ["source catalog text drift",x=>x.catalog_utf8+=" "],
 ["provider catalog text drift",x=>x.provider_catalog_utf8+=" "],
 ["source catalog parsed drift",x=>x.catalog.sources[0].source_identity.bytes++],
 ["provider catalog parsed drift",x=>x.providers.count=12],
 ["string run id",x=>x.run.id=String(x.run.id)],
 ["run attempt2",x=>x.run.run_attempt=2],
 ["string attempt",x=>x.run.run_attempt="1"],
 ["completed run",x=>x.run.status="completed"],
 ["manual dispatch",x=>x.run.event="workflow_dispatch"],
 ["other branch",x=>x.run.head_branch="other"],
 ["other repository",x=>x.run.repository.full_name="other/repo"],
 ["old workflow",x=>x.run.path=".github/workflows/original196-h10-memory-repair-one-source-current13-artifact-only.yml"],
 ["wrong job total",x=>x.jobs.total_count=2],
 ["extra job",x=>x.jobs.jobs.push(clone(x.jobs.jobs[0]))],
 ["string job id",x=>x.jobs.jobs[0].id=String(x.jobs.jobs[0].id)],
 ["wrong job run",x=>x.jobs.jobs[0].run_id++],
 ["completed job",x=>x.jobs.jobs[0].status="completed"],
 ["wrong job name",x=>x.jobs.jobs[0].name+="x"],
 ["wrong job head",x=>x.jobs.jobs[0].head_sha="4".repeat(40)],
 ["string probe id",x=>x.probe.id=String(x.probe.id)],
 ["expired probe",x=>x.probe.expired=true],
 ["wrong probe run",x=>x.probe.workflow_run.id++],
 ["wrong probe head",x=>x.probe.workflow_run.head_sha="5".repeat(40)],
 ["old artifact prefix",x=>x.probe.name=x.probe.name.replace("kernel","memory")],
 ["expired context",x=>x.context.expired=true],
 ["wrong context head",x=>x.context.workflow_run.head_sha="6".repeat(40)],
 ["missing original success",x=>x.original_successes=[]],
 ["unsupported tool",x=>x.original_successes[0].tool="other"],
 ["wrong source success",x=>x.original_successes[0].source_git_blob="4bc0ed5e9cd28ce8f1eda68126aa948730d789e1"],
 ["SHA argument supplied",x=>x.original_successes[0].arguments.sha="7".repeat(40)],
 ["wrong create path",x=>x.original_successes[0].arguments.path+="x"],
 ["wrong create bytes",x=>x.original_successes[0].arguments.content+=" "],
 ["error response",x=>x.original_successes[0].original_response.isError=true],
 ["extra response key",x=>x.original_successes[0].original_response.structuredContent.extra=true],
 ["two creation parents",x=>x.original_successes[0].full_creation_commit.parents.push({sha:"8".repeat(40)})],
 ["modified instead of added",x=>x.original_successes[0].full_creation_commit.files[0].status="modified"],
 ["wrong creation blob",x=>x.original_successes[0].full_creation_commit.files[0].sha="9".repeat(40)],
 ["extra creation file",x=>x.original_successes[0].full_creation_commit.files.push(clone(x.original_successes[0].full_creation_commit.files[0]))]
 ];
 const negatives=negativeDefinitions.map(([name,change])=>{const x=clone(admitted);change(x);let error=null;try{render(x,H);}catch(e){error=String(e);}if(!error)throw Error("accepted typed mutant "+name);return{name,rejected:true,error};});
 return{schema:"ENV_H10_KERNEL_ONE_TYPED_AUTHORITY_FIXTURES_V1",all_inputs_synthetic:true,authorization:false,network_or_native_actions:0,positive_count:positives.length,positives,negative_count:negatives.length,rejected:negatives.length,negatives,binding_field_count:31,admission_field_count:7,synthetic_output_identities:{binding:file.content_identity,raw_admission:H(final.raw_admission)},qualification:"The actual inert renderer is executed only in pure JavaScript against explicit synthetic fixtures. No file creation, admission, runtime or native authority results."};
}
