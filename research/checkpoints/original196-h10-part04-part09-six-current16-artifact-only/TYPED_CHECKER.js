function checkH10Current16Typed(I,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const checks=[],negative=[],ck=(x,n)=>{checks.push({label:n,pass:!!x});if(!x)throw Error("typed "+n);};
 const block=(t,n)=>{const a=t.split("\n"),s=a.findIndex(x=>new RegExp("^def "+n+"\\(").test(x));if(s<0)throw Error(n);let e=s+1;while(e<a.length&&(!/^\S/.test(a[e])||/^#/.test(a[e])))e++;return a.slice(s,e).join("\n")+"\n";};
 const render=Function(I.renderer+";return renderH10Part04Part09Authority;")();
 const prepared=JSON.parse(I.manifest),m=clone(prepared);
 m.status="ROOT_FROZEN_FOR_ONE_EXECUTION";
 m.review_evidence.current_distinct_control_review={fixture_only:true,identity:H("SYNTHETIC ROOT CONTROL CURRENT16\n")};
 m.review_evidence.Root_freeze_review={fixture_only:true,identity:H("SYNTHETIC ROOT FREEZE CURRENT16\n")};
 const manifest_utf8=JSON.stringify(m,null,2)+"\n",head=H("SYNTHETIC CURRENT16 HEAD; NO ACTUAL RUN\n").git_blob;
 const run={id:990000000001,run_attempt:1,status:"in_progress",event:"push",head_branch:"main",repository:{full_name:m.repository},path:m.workflow_path,head_sha:head,workflow_id:990000000002};
 const job={id:990000000003,run_id:run.id,status:"in_progress",name:m.workflow_job_name,head_sha:head};
 const artifact=(id,label)=>({id,expired:false,workflow_run:{id:run.id,head_sha:head},name:m.prefix.split("/").at(-1)+"-"+run.id+"-"+label});
 const input={prepared_manifest:prepared,manifest:m,manifest_utf8,manifest_identity:H(manifest_utf8),catalog:JSON.parse(I.catalog),providers:JSON.parse(I.providers),catalog_utf8:I.catalog,provider_catalog_utf8:I.providers,run,jobs:{total_count:1,jobs:[job]},probe:artifact(990000000004,"audit-probe"),context:artifact(990000000005,"initial-context-metadata")};
 const initial=render(input,H);
 ck(initial.files.length===6&&initial.admission===null&&initial.raw_admission===null,"six synthetic bindings before real create evidence");
 const synthetic=initial.files.map((f,i)=>{
  const commit=H("SYNTHETIC CREATE "+i+"; NEVER PUBLISHED\n").git_blob;
  return{tool:"mcp__codex_apps__github_create_file",source_git_blob:f.binding.source.git_blob,arguments:{repository_full_name:m.repository,branch:m.branch,path:f.path,message:"SYNTHETIC FIXTURE ONLY",content:f.content_utf8},original_response:{isError:false,structuredContent:{commit_sha:commit}},full_creation_commit:{sha:commit,parents:[{sha:head}],files:[{filename:f.path,status:"added",sha:f.content_identity.git_blob}]}};
 });
 input.original_successes=synthetic;
 const result=render(input,H);
 ck(result.files.length===6&&result.admission.entries.length===6&&Object.keys(result.admission).length===7,"actual renderer six successes/seven fields");
 ck(typeof result.admission.run_id==="string"&&Number.isInteger(result.admission.run_attempt)&&result.admission.run_attempt===1,"typed string run/integer attempt");
 ck(result.repository_mutations_performed===0&&result.native_processes_performed===0,"renderer is inert");
 const rows=[...input.providers.accepted_pairs,...input.providers.compiled_proof_providers],byModule=new Map(rows.map(p=>[p.module,p]));
 for(let i=0;i<6;i++){
  const t=input.catalog.sources[i],f=result.files[i],dep=t.imports.filter(x=>x.startsWith("P196.")).map(module=>{
   if(byModule.has(module)){const p=byModule.get(module);return{kind:"COPIED_EXACT_PROVIDER",module,source:p.source,object:p.object};}
   const j=input.catalog.sources.findIndex(x=>x.module===module);if(j<0||j>=i)throw Error("dependency order");
   const p=input.catalog.sources[j];return{kind:"PLANNED_EARLIER_FRESH_TARGET",module,source:p.source_identity,target_index:j+1,ordered_audits:p.exact_ordered_audit_names,verification_scope:p.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};
  });
  const expected={schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:m.repository,branch:m.branch,run_id:String(run.id),run_attempt:1,head,workflow_id:run.workflow_id,workflow_path:m.workflow_path,job_id:job.id,job_name:m.workflow_job_name,owner_anchor:8297535583,claim_marker:m.claim_marker,manifest:H(manifest_utf8),controller:m.controller_identity,source_catalog:m.source_catalog,provider_catalog:m.provider_catalog,module:t.module,source:t.source_identity,ordered_audits:t.exact_ordered_audit_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,max_original_compiler_entries:1,probe_artifact:input.probe.id,initial_context_artifact:input.context.id,direct_project_dependency_plan:dep,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",excluded_prior_sources:m.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:m.global_source_entry_prefix+"/"+t.source_identity.git_blob+".json"};
  ck(Object.keys(f.binding).length===31&&eq(f.binding,expected),"Python root_binding_expected translation target"+(i+1));
  ck(eq(H(f.content_utf8),f.content_identity)&&eq(JSON.parse(f.content_utf8),expected),"target"+(i+1)+" whole serialized binding");
  ck(dep.length===1&&dep[0].kind===(i===0?"COPIED_EXACT_PROVIDER":"PLANNED_EARLIER_FRESH_TARGET"),"target"+(i+1)+" precise copied/same-run parent plan");
 }
 const authorityBody=block(I.controller,"root_file_creation_authority");
 const cardinalityLine='if len(ids) > 6 or len(ids) != len(set(ids)) or any(source not in TARGET_SOURCES for source in ids):';
 ck(authorityBody.includes(cardinalityLine),"actual Python cardinality clause extracted");
 const begin="<!-- FFBA_ROOT_H10_PART04_PART09_CURRENT16_FIRST_ENTRY_ADMISSIONS_V1 -->",end="<!-- /FFBA_ROOT_H10_PART04_PART09_CURRENT16_FIRST_ENTRY_ADMISSIONS_V1 -->";
 function authority(raw,target,bindingIdentity,allowAbsent=false,commits=synthetic.map(x=>x.full_creation_commit)){
  const count=s=>raw.split(s).length-1,bc=count(begin),ec=count(end);
  if(bc===0&&ec===0&&allowAbsent)return null;
  if(bc!==1||ec!==1)throw Error("unique delimiters");
  const b=raw.indexOf(begin)+begin.length,e=raw.indexOf(end);
  if(b>=e)throw Error("reversed delimiters");
  const text=raw.slice(b,e).trim();if(text.includes(String.fromCharCode(96).repeat(3)))throw Error("Markdown");
  const q=JSON.parse(text);
  if(!q||Array.isArray(q)||!eq(Object.keys(q).sort(),["schema","repository","run_id","run_attempt","head","manifest","entries"].sort())||typeof q.run_id!=="string"||!Number.isInteger(q.run_attempt)||!Array.isArray(q.entries))throw Error("seven-field schema/type");
  if(q.schema!=="FFBA_ROOT_H10_PART04_PART09_CURRENT16_FIRST_ENTRY_ADMISSIONS_V1"||q.repository!==m.repository||q.run_id!==String(run.id)||q.run_attempt!==1||q.head!==head||!eq(q.manifest,H(manifest_utf8)))throw Error("original run identity");
  const ids=q.entries.map(x=>x.source_git_blob),selected=input.catalog.sources.map(t=>t.source_identity.git_blob);
  if(ids.length>6||ids.length!==new Set(ids).size||ids.some(x=>!selected.includes(x)))throw Error("actual Python source admission bound");
  const matches=q.entries.filter(x=>x.source_git_blob===target.source_identity.git_blob);
  if(!matches.length&&allowAbsent)return null;
  if(matches.length!==1)throw Error("exact source success");
  const entry=matches[0],path=m.global_source_entry_prefix+"/"+target.source_identity.git_blob+".json";
  const request={repository_full_name:m.repository,branch:m.branch,path,content_identity:bindingIdentity,sha_argument_supplied:false};
  if(entry.tool!=="mcp__codex_apps__github_create_file"||!eq(entry.request,request)||entry.response_disposition!=="ORIGINAL_SUCCESS_RESULT_COLLECTED")throw Error("supported create only");
  const response=entry.response||{};
  if(!eq(Object.keys(response),["commit_sha"])||!(/^[a-f0-9]{40}$/).test(response.commit_sha||""))throw Error("original connector response");
  const commit=commits.find(c=>c.sha===response.commit_sha),fs=commit?.files||[];
  if(!commit||commit.parents.length!==1||fs.length!==1||fs[0].filename!==path||fs[0].status!=="added"||fs[0].sha!==bindingIdentity.git_blob)throw Error("sole added file");
  return{original_connector_record:entry,commit:response.commit_sha,single_added_file_commit_verified:true,creation_method_authority:"ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE",HTTP_status_not_exposed_by_connector:true};
 }
 for(let i=0;i<6;i++)ck(authority(result.raw_admission,input.catalog.sources[i],result.files[i].content_identity).single_added_file_commit_verified,"actual admission predicates accept renderer target"+(i+1));
 const wrap=q=>begin+"\n"+JSON.stringify(q,null,2)+"\n"+end;
 const partial=clone(result.admission);partial.entries=partial.entries.slice(0,5);
 ck(authority(wrap(partial),input.catalog.sources[0],result.files[0].content_identity)!==null&&authority(wrap(partial),input.catalog.sources[5],result.files[5].content_identity,true)===null,"Python permits partial<=6 but missing target remains absent");
 ck(block(I.controller,"await_root_bindings").includes("if len(ROOT_BINDINGS) == len(TARGETS):"),"wait still requires all six complete bindings");

 const reject=(label,fn)=>{let error=null;try{fn();}catch(e){error=String(e);}negative.push({label,rejected:error!==null,error});if(error===null)throw Error("accepted mutant "+label);};
 const refresh=x=>{x.manifest_utf8=JSON.stringify(x.manifest,null,2)+"\n";x.manifest_identity=H(x.manifest_utf8);};
 const mutateRender=(label,mutate)=>reject(label,()=>{const x=clone(input);mutate(x);render(x,H);});
 const edits=[
  ["run retry",x=>x.run.run_attempt=2],["wrong event",x=>x.run.event="workflow_dispatch"],["wrong branch",x=>x.run.head_branch="test"],["completed run",x=>x.run.status="completed"],["wrong repository",x=>x.run.repository.full_name="other/repo"],["wrong workflow",x=>x.run.path=".github/workflows/other.yml"],
  ["two jobs",x=>x.jobs.total_count=2],["wrong job head",x=>x.jobs.jobs[0].head_sha="0".repeat(40)],["wrong job run",x=>x.jobs.jobs[0].run_id++],["wrong job name",x=>x.jobs.jobs[0].name+="x"],
  ["expired probe",x=>x.probe.expired=true],["old namespace probe",x=>x.probe.name=x.probe.name.replace("current16","current13")],["wrong context suffix",x=>x.context.name=x.context.name.replace("initial-context-metadata","cohort-final")],["wrong context head",x=>x.context.workflow_run.head_sha="0".repeat(40)],
  ["unfrozen manifest",x=>{x.manifest.status="PREPARED";refresh(x);}],["unauthorized freeze limits",x=>{x.manifest.limits.threads=2;refresh(x);}],
  ["live historical owner",x=>{x.manifest.owner_anchor=8211901373;x.prepared_manifest.owner_anchor=8211901373;refresh(x);}],
  ["pending source peer",x=>{x.manifest.review_evidence.source_review.status="PENDING";x.prepared_manifest.review_evidence.source_review.status="PENDING";refresh(x);}],
  ["five sources coherent catalog",x=>{x.catalog.sources.pop();x.catalog_utf8=JSON.stringify(x.catalog);x.manifest.source_catalog=H(x.catalog_utf8);x.prepared_manifest.source_catalog=x.manifest.source_catalog;refresh(x);}],
  ["wrong source order coherent catalog",x=>{[x.catalog.sources[0],x.catalog.sources[1]]=[x.catalog.sources[1],x.catalog.sources[0]];x.catalog_utf8=JSON.stringify(x.catalog);x.manifest.source_catalog=H(x.catalog_utf8);x.prepared_manifest.source_catalog=x.manifest.source_catalog;refresh(x);}],
  ["fifteen providers coherent catalog",x=>{x.providers.count=15;x.providers.compiled_proof_providers.pop();x.provider_catalog_utf8=JSON.stringify(x.providers);x.manifest.provider_catalog=H(x.provider_catalog_utf8);x.prepared_manifest.provider_catalog=x.manifest.provider_catalog;refresh(x);}],
  ["five original successes",x=>x.original_successes.pop()],["seven original successes",x=>x.original_successes.push(clone(x.original_successes[0]))],
  ["wrong supported tool",x=>x.original_successes[0].tool="other"],["create source order",x=>x.original_successes[0].source_git_blob=x.original_successes[1].source_git_blob],
  ["overwrite sha argument",x=>x.original_successes[0].arguments.sha="0".repeat(40)],["create wrong path",x=>x.original_successes[0].arguments.path+="x"],["create wrong content",x=>x.original_successes[0].arguments.content+=" "],
  ["connector error",x=>x.original_successes[0].original_response.isError=true],["extra response key",x=>x.original_successes[0].original_response.structuredContent.extra=1],
  ["creation modified not added",x=>x.original_successes[0].full_creation_commit.files[0].status="modified"],["creation two files",x=>x.original_successes[0].full_creation_commit.files.push(clone(x.original_successes[0].full_creation_commit.files[0]))],
  ["creation two parents",x=>x.original_successes[0].full_creation_commit.parents.push({sha:head})],["creation wrong file blob",x=>x.original_successes[0].full_creation_commit.files[0].sha="0".repeat(40)]
 ];
 for(const [label,mutate]of edits)mutateRender(label,mutate);
 const a0=input.catalog.sources[0],b0=result.files[0].content_identity;
 const amut=(label,f)=>reject("Python predicate "+label,()=>{const q=clone(result.admission),cs=clone(synthetic.map(x=>x.full_creation_commit));f(q,cs);return authority(wrap(q),a0,b0,false,cs);});
 for(const[label,f]of [
  ["extra field",q=>q.extra=1],["numeric run_id",q=>q.run_id=Number(q.run_id)],["boolean attempt",q=>q.run_attempt=true],["retry attempt",q=>q.run_attempt=2],["wrong schema",q=>q.schema+="x"],["wrong repo",q=>q.repository="other/repo"],["wrong run",q=>q.run_id+="0"],["wrong head",q=>q.head="0".repeat(40)],["wrong manifest",q=>q.manifest.git_blob="0".repeat(40)],
  ["seven entries",q=>q.entries.push(clone(q.entries[0]))],["duplicate within six",q=>q.entries[5]=clone(q.entries[0])],["unselected source",q=>q.entries[5].source_git_blob="0".repeat(40)],
  ["missing target without allow_absent",q=>q.entries.shift()],["wrong tool",q=>q.entries[0].tool="other"],["extra request field",q=>q.entries[0].request.extra=1],["overwrite flag",q=>q.entries[0].request.sha_argument_supplied=true],
  ["wrong binding identity",q=>q.entries[0].request.content_identity.sha256="0".repeat(64)],["wrong request path",q=>q.entries[0].request.path+="x"],["wrong response disposition",q=>q.entries[0].response_disposition="UNCOLLECTED"],["extra response key",q=>q.entries[0].response.extra=1],
  ["nonhex creation hash",q=>q.entries[0].response.commit_sha="z".repeat(40)],["unknown creation hash",q=>q.entries[0].response.commit_sha="0".repeat(40)],
  ["two creation parents",(q,cs)=>cs[0].parents.push({sha:head})],["two added files",(q,cs)=>cs[0].files.push(clone(cs[0].files[0]))],["modified existing binding",(q,cs)=>cs[0].files[0].status="modified"],["different created bytes",(q,cs)=>cs[0].files[0].sha="0".repeat(40)]
 ])amut(label,f);
 reject("Python predicate duplicate begin",()=>authority(begin+"\n"+result.raw_admission,a0,b0));
 reject("Python predicate duplicate end",()=>authority(result.raw_admission+"\n"+end,a0,b0));
 reject("Python predicate reversed markers",()=>authority(end+"\n"+JSON.stringify(result.admission)+"\n"+begin,a0,b0));
 reject("Python predicate fenced JSON",()=>authority(begin+"\n"+String.fromCharCode(96).repeat(3)+JSON.stringify(result.admission)+String.fromCharCode(96).repeat(3)+"\n"+end,a0,b0));
 return{schema:"ENV_H10_PART04_PART09_CURRENT16_TYPED_FIXTURE_V1",fixture_only:true,actual_authority:false,status:"PASS",positive_comparisons:checks.length,rejected_negatives:negative.length,checks,negative,
 tested_python_bodies:{root_binding_expected:H(block(I.controller,"root_binding_expected")),root_file_creation_authority:H(authorityBody),await_root_bindings:H(block(I.controller,"await_root_bindings"))},
 exact_python_cardinality_clause:cardinalityLine,translation_boundary:"Direct predicate translation of root_file_creation_authority through sole-added commit validation; immutable direct JSON fixture, no API action. Python itself was not executed. Partial<=6 admission is allowed by Python, but await requires six complete bindings.",
 synthetic_rendered_output:result,python_executed:false,native_processes:0,repository_mutations:0};
}
