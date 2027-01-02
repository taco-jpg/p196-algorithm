function prebadgeTypedFixture(inputs,H) {
 const m=JSON.parse(JSON.stringify(inputs.prepared_manifest));
 m.status="ROOT_FROZEN_FOR_ONE_EXECUTION";
 m.review_evidence.current_distinct_control_review={status:"SYNTHETIC_STATIC_FIXTURE_NOT_REAL_CONTROL",identity:H("synthetic static control only\n")};
 m.review_evidence.Root_freeze_review={status:"SYNTHETIC_STATIC_FIXTURE_ONLY"};
 const utf8=JSON.stringify(m,null,2)+"\n",head="a".repeat(40),id=99970001;
 return {prepared_manifest:inputs.prepared_manifest,manifest:m,manifest_utf8:utf8,manifest_identity:H(utf8),catalog:inputs.catalog,catalog_utf8:inputs.catalog_utf8,providers:inputs.providers,provider_catalog_utf8:inputs.provider_catalog_utf8,
 run:{id,run_attempt:1,status:"in_progress",event:"push",head_branch:"main",repository:{full_name:"taco-jpg/p196-algorithm"},path:m.workflow_path,head_sha:head,workflow_id:99970002},
 jobs:{total_count:1,jobs:[{id:99970003,run_id:id,status:"in_progress",name:m.workflow_job_name,head_sha:head}]},
 probe:{id:99970004,expired:false,workflow_run:{id,head_sha:head},name:inputs.stem+"-"+id+"-audit-probe"},
 context:{id:99970005,expired:false,workflow_run:{id,head_sha:head},name:inputs.stem+"-"+id+"-initial-context-metadata"}};
}
function prebadgeOriginalSuccessFixture(base,render,H) {
 const x=JSON.parse(JSON.stringify(base)),out=render(x,H);
 x.original_successes=out.files.map((f,i)=>({tool:"mcp__codex_apps__github_create_file",source_git_blob:f.binding.source.git_blob,
 arguments:{repository_full_name:"taco-jpg/p196-algorithm",branch:"main",path:f.path,message:"SYNTHETIC STATIC FIXTURE ONLY - no API request",content:f.content_utf8},
 original_response:{isError:false,structuredContent:{commit_sha:String(i+1).repeat(40)}},
 full_creation_commit:{sha:String(i+1).repeat(40),parents:[{sha:"b".repeat(40)}],files:[{filename:f.path,status:"added",sha:f.content_identity.git_blob}]}}));return x;
}
function prebadgeTypedMutationCases() {
 return [
 ["manifest identity",x=>x.manifest_identity.sha256="0".repeat(64)],
 ["catalog identity",x=>x.catalog_utf8+=" "],
 ["provider identity",x=>x.provider_catalog_utf8+=" "],
 ["frozen status",x=>{x.manifest.status="PREPARED";}],
 ["unapproved manifest field",x=>{x.manifest.owner_anchor=8211901373;}],
 ["prepared owner",x=>{x.prepared_manifest.owner_anchor=8211901373;x.manifest.owner_anchor=8211901373;}],
 ["run id string",x=>x.run.id=String(x.run.id)],
 ["run id fractional",x=>x.run.id+=0.5],
 ["attempt string",x=>x.run.run_attempt="1"],
 ["attempt second",x=>x.run.run_attempt=2],
 ["completed run",x=>x.run.status="completed"],
 ["manual event",x=>x.run.event="workflow_dispatch"],
 ["wrong branch",x=>x.run.head_branch="other"],
 ["wrong repo",x=>x.run.repository.full_name="other/repository"],
 ["wrong workflow",x=>x.run.path="old/workflow.yml"],
 ["multiple jobs count",x=>x.jobs.total_count=2],
 ["missing actual job",x=>x.jobs.jobs=[]],
 ["job id string",x=>x.jobs.jobs[0].id=String(x.jobs.jobs[0].id)],
 ["job run mismatch",x=>x.jobs.jobs[0].run_id++],
 ["job completed",x=>x.jobs.jobs[0].status="completed"],
 ["wrong job name",x=>x.jobs.jobs[0].name+=" wrong"],
 ["job head mismatch",x=>x.jobs.jobs[0].head_sha="c".repeat(40)],
 ["probe id string",x=>x.probe.id=String(x.probe.id)],
 ["probe expired",x=>x.probe.expired=true],
 ["probe wrong run",x=>x.probe.workflow_run.id++],
 ["probe wrong head",x=>x.probe.workflow_run.head_sha="c".repeat(40)],
 ["probe wrong name",x=>x.probe.name+=" wrong"],
 ["context id string",x=>x.context.id=String(x.context.id)],
 ["context expired",x=>x.context.expired=true],
 ["context wrong run",x=>x.context.workflow_run.id++],
 ["context wrong head",x=>x.context.workflow_run.head_sha="c".repeat(40)],
 ["context wrong name",x=>x.context.name+=" wrong"],
 ["missing supported success",x=>x.original_successes.pop()],
 ["extra supported success",x=>x.original_successes.push(x.original_successes[0])],
 ["wrong original tool",x=>x.original_successes[0].tool="replace_file"],
 ["wrong original source",x=>x.original_successes[0].source_git_blob="0".repeat(40)],
 ["SHA overwrite argument",x=>x.original_successes[0].arguments.sha="0".repeat(40)],
 ["wrong create repo",x=>x.original_successes[0].arguments.repository_full_name="other/repository"],
 ["wrong create branch",x=>x.original_successes[0].arguments.branch="other"],
 ["wrong create path",x=>x.original_successes[0].arguments.path+="x"],
 ["wrong exact create content",x=>x.original_successes[0].arguments.content+=" "],
 ["uncertain original response",x=>x.original_successes[0].original_response.isError=true],
 ["missing success commit",x=>x.original_successes[0].original_response.structuredContent={}],
 ["extra response key",x=>x.original_successes[0].original_response.structuredContent.extra=1],
 ["invalid commit hash",x=>x.original_successes[0].original_response.structuredContent.commit_sha="pending"],
 ["creation commit mismatch",x=>x.original_successes[0].full_creation_commit.sha="c".repeat(40)],
 ["creation merge parent",x=>x.original_successes[0].full_creation_commit.parents.push({sha:"c".repeat(40)})],
 ["creation extra file",x=>x.original_successes[0].full_creation_commit.files.push(x.original_successes[0].full_creation_commit.files[0])],
 ["creation changed path",x=>x.original_successes[0].full_creation_commit.files[0].filename+="x"],
 ["creation overwritten file",x=>x.original_successes[0].full_creation_commit.files[0].status="modified"],
 ["creation wrong blob",x=>x.original_successes[0].full_creation_commit.files[0].sha="0".repeat(40)],
 ["success order swapped",x=>x.original_successes.reverse()]
 ];
}
function checkPrebadgeTypedAuthority(inputs,H) {
 const render=Function(inputs.renderer+";return "+inputs.renderer_name+";")(),base=prebadgeTypedFixture(inputs,H),full=prebadgeOriginalSuccessFixture(base,render,H),plain=render(base,H),complete=render(full,H),checks=[],failures=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(label,pass){checks.push({label,pass:pass===true});if(pass!==true)failures.push(label);}
 ck("synthetic uncreated bindings count3",plain.files.length===3&&plain.admission===null);
 ck("three complete original success joins",complete.files.length===3&&complete.admission.entries.length===3);
 ck("all31-field bindings",complete.files.every(f=>Object.keys(f.binding).length===31));
 ck("all typed fresh run strings",complete.files.every(f=>typeof f.binding.run_id==="string"&&Number.isInteger(f.binding.run_attempt)&&f.binding.run_attempt===1));
 ck("fresh original paths only",complete.files.every(f=>f.path===inputs.prepared_manifest.global_source_entry_prefix+"/"+f.binding.source.git_blob+".json"));
 ck("new live owner preserved",complete.files.every(f=>f.binding.owner_anchor===8297535583));
 ck("first target uses two exact copied dependencies",complete.files[0].binding.direct_project_dependency_plan.length===2&&complete.files[0].binding.direct_project_dependency_plan.every(p=>p.kind==="COPIED_EXACT_PROVIDER"));
 ck("two planned same-run parent edges",complete.files.slice(1).every((f,i)=>f.binding.direct_project_dependency_plan.length===1&&f.binding.direct_project_dependency_plan[0].kind==="PLANNED_EARLIER_FRESH_TARGET"&&f.binding.direct_project_dependency_plan[0].target_index===i+1));
 ck("seven-field typed admission",Object.keys(complete.admission).length===7&&typeof complete.admission.run_id==="string"&&complete.admission.run_attempt===1);
 const begin=inputs.prepared_manifest.root_binding_details.admission_delimiters[0],end=inputs.prepared_manifest.root_binding_details.admission_delimiters[1];
 ck("one exact current delimiter pair",complete.raw_admission.split(begin).length===2&&complete.raw_admission.split(end).length===2&&complete.raw_admission.startsWith(begin)&&complete.raw_admission.endsWith(end));
 ck("literal original admission parser reproduces object",eq(JSON.parse(complete.raw_admission.slice(begin.length,complete.raw_admission.length-end.length).trim()),complete.admission));
 const line=inputs.controller.match(/if len\(ids\) > (\d+) or len\(ids\) != len\(set\(ids\)\) or any\(source not in TARGET_SOURCES for source in ids\):/);
 const currentBound=Number(line?.[1]),ids=complete.admission.entries.map(e=>e.source_git_blob),allowed=new Set(inputs.catalog.sources.map(t=>t.source_identity.git_blob));
 const accepted=(a,bound)=>!(a.length>bound||a.length!==new Set(a).size||a.some(s=>!allowed.has(s)));
 ck("actual Python admission bound extracted as3",currentBound===3);
 ck("actual three-success fixture accepted by Python clause translation",accepted(ids,currentBound));
 ck("historical len1 defect reproduces rejection",!accepted(ids,1));
 ck("duplicate and unknown sources rejected",!accepted([ids[0],ids[0]],currentBound)&&!accepted(["0".repeat(40)],currentBound)&&!accepted([...ids,ids[0]],currentBound));
 const negatives=[];
 for(const[name,mutate]of prebadgeTypedMutationCases()){const x=JSON.parse(JSON.stringify(full));mutate(x);let rejected=false;try{render(x,H);}catch(err){rejected=true;}negatives.push({name,rejected});}
 ck("all typed original-authority mutants rejected",negatives.every(q=>q.rejected));
 return{schema:"PREBADGE_CURRENT7_TYPED_AUTHORITY_FIXTURES_V1",fixture_kind:"SYNTHETIC_STATIC_ONLY_NO_SOURCE_CLAIMS",positive_count:checks.length,negative_count:negatives.length,failures,checks,negatives,actual_python_cardinality_line:line?.[0],python_execution:false};
}
