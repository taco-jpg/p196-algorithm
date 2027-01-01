// Inert Root-only renderer. No network, source entry, repository mutation, or native process.
function renderC13K7Authority(input, identityOf) {
 const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const ensure=(ok,label)=>{if(!ok)throw Error(label);};
 const exactKeys=(v,keys)=>v&&typeof v==="object"&&!Array.isArray(v)&&eq(Object.keys(v).sort(),[...keys].sort());
 const {prepared_manifest_utf8,manifest_utf8,manifest_identity:mid,catalog_utf8,providers_utf8,run,jobs,probe,context}=input;
 ensure(typeof identityOf==="function","Exact identity helper required");
 const prepared=JSON.parse(prepared_manifest_utf8),m=JSON.parse(manifest_utf8),catalog=JSON.parse(catalog_utf8),providers=JSON.parse(providers_utf8);
 ensure(eq(identityOf(prepared_manifest_utf8),{"bytes":146380,"sha256":"10e676104175a52059f810be030a8e00d5302ff25bf06caafb48b5c260736fb3","git_blob":"4db320144091dbc1cf3b19f3322408cf3d7827db"}),"Exact prepared manifest required");
 ensure(eq(identityOf(manifest_utf8),mid),"Frozen manifest full identity differs");
 ensure(eq(identityOf(catalog_utf8),m.source_catalog)&&eq(identityOf(providers_utf8),m.provider_catalog),"Exact catalog/provider bytes required");
 ensure(m.status==="ROOT_FROZEN_FOR_ONE_EXECUTION","Exact frozen status required");
 const a=JSON.parse(JSON.stringify(prepared)),b=JSON.parse(JSON.stringify(m));
 for(const v of[a,b]){delete v.status;delete v.review_evidence.current_distinct_control_review;delete v.review_evidence.Root_freeze_review;}
 ensure(eq(a,b),"Only status and the two declared review fields may change at freeze");
 ensure(m.repository==="taco-jpg/p196-algorithm"&&m.branch==="main"&&m.owner_anchor===8211901373,"Repository/owner differs");
 ensure(Number.isSafeInteger(run.id)&&run.id>0&&run.run_attempt===1&&run.status==="in_progress"&&run.event==="push"&&run.head_branch==="main"&&run.repository.full_name===m.repository&&run.path===m.workflow_path&&/^[0-9a-f]{40}$/.test(run.head_sha),"Actual original run metadata differs");
 ensure(Number.isSafeInteger(run.workflow_id)&&jobs.total_count===1&&jobs.jobs.length===1,"Exactly one original job required");
 const job=jobs.jobs[0];
 ensure(Number.isSafeInteger(job.id)&&job.run_id===run.id&&job.status==="in_progress"&&job.name===m.workflow_job_name,"Actual original job metadata differs");
 for(const[artifact,suffix]of[[probe,"audit-probe"],[context,"initial-context-metadata"]]){
  ensure(Number.isSafeInteger(artifact.id)&&artifact.id>0&&artifact.expired===false&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&artifact.name==="ffba-c13-quartet-original-k7-five-source-repair01-artifact-only-"+String(run.id)+"-"+suffix,"Exact probe/context metadata differs");
 }
 ensure(probe.id!==context.id,"Probe and context must be distinct original artifacts");
 ensure(catalog.sources.length===5&&providers.count===330&&providers.accepted_pairs.length===311&&providers.compiled_proof_providers.length===19&&providers.donors.length===20,"Exact five-source/330-provider/20-donor scope required");
 const ordered=["e4e5c850e31995ac2998284429e5b4d3ce8bd53a","e73756bf350397a471c4c2c1646daddc21aa0edb","4443e48af386eb948f5a6e3596f19b62d08392ff","b3f4f43713dab0b9855c15be8c1a9e39f71d5881","55015bb61c0e4da67908e27eaa22d0f9727e49b1"];
 ensure(eq(catalog.sources.map(t=>t.source_identity.git_blob),ordered),"Exact five source order required");
 const policy=m.zero_entry_continuation_policy;
 ensure(policy.source_contracts.length===1&&policy.source_contracts[0].source.git_blob===ordered[2]&&policy.source_contracts[0].original_target_index===6&&policy.source_contracts[0].current_target_index===3,"Exact original4443/current3 policy required");
 const authority=policy.source_contracts[0],original=input.original_global_file;
 ensure(original&&original.path===authority.original_global_path&&eq(identityOf(original.content_utf8),authority.original_binding_identity)&&original.content_utf8===authority.original_binding_full_utf8,"Original4443 global file must remain byte-identical");
 const initial=new Map([...providers.accepted_pairs,...providers.compiled_proof_providers].map(p=>[p.module,p]));
 const selected=new Map(catalog.sources.map((t,i)=>[t.module,[i+1,t]]));
 const freshKeys=["schema","status","repository","branch","run_id","run_attempt","head","workflow_id","workflow_path","job_id","job_name","owner_anchor","claim_marker","manifest","controller","source_catalog","provider_catalog","module","source","ordered_audits","verification_scope","proof_claim","max_original_compiler_entries","probe_artifact","initial_context_artifact","direct_project_dependency_plan","fresh_dependency_policy","excluded_prior_sources","prior_http403_not_resolved_or_retried","root_create_only_file_required","global_entry_path"];
 const continuedKeys=[...freshKeys,"maximum_total_selected_source_native_entries","original_run_authority","recursive_continuation","original_global_entry_path","continuation_entry_path"];
 const files=catalog.sources.map((t,i)=>{
  const continued=i===2,source=t.source_identity,base=continued?m.global_continuation_entry_prefix:m.global_source_entry_prefix,path=base+"/"+source.git_blob+".json";
  const plan=t.imports.filter(n=>n.startsWith("P196.")).map(module=>{
   if(initial.has(module)){const p=initial.get(module);return{kind:"COPIED_EXACT_PROVIDER",module,source:p.source,object:p.object};}
   const pair=selected.get(module);ensure(pair&&pair[0]<i+1,"Selected dependency must precede consumer");
   const[index,p]=pair;return{kind:"PLANNED_EARLIER_FRESH_TARGET",module,source:p.source_identity,target_index:index,ordered_audits:p.exact_ordered_audit_names,verification_scope:p.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};
  });
  const binding={schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:m.repository,branch:m.branch,run_id:String(run.id),run_attempt:1,head:run.head_sha,workflow_id:run.workflow_id,workflow_path:m.workflow_path,job_id:job.id,job_name:m.workflow_job_name,owner_anchor:m.owner_anchor,claim_marker:m.claim_marker,manifest:mid,controller:m.controller_identity,source_catalog:m.source_catalog,provider_catalog:m.provider_catalog,module:t.module,source,ordered_audits:t.exact_ordered_audit_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,max_original_compiler_entries:1,probe_artifact:probe.id,initial_context_artifact:context.id,direct_project_dependency_plan:plan,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",excluded_prior_sources:m.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:path};
  if(continued){
   ensure(path===authority.proposed_once_only_continuation_path,"Original4443 sole continuation path required");
   Object.assign(binding,{schema:policy.current_binding_schema,status:"ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT",maximum_total_selected_source_native_entries:1,original_run_authority:{run_id:policy.original_run_id,run_attempt:1,head:policy.original_head,job_id:policy.original_job_id,binding_path:authority.original_global_path,binding_identity:authority.original_binding_identity,binding_commit:authority.original_binding_commit,binding_schema:policy.original_binding_schema,summary_record:authority.original_summary_record,evidence:policy.pins,original_native_entries:0,status:"UNENTERED_BLOCKED"},recursive_continuation:false,original_global_entry_path:authority.original_global_path,continuation_entry_path:path});
  }
  ensure(exactKeys(binding,continued?continuedKeys:freshKeys)&&typeof binding.run_id==="string","Exact typed31/36-field binding required");
  const content_utf8=JSON.stringify(binding,null,2)+"\n",content_identity=identityOf(content_utf8);
  return{target_index:i+1,source:source.git_blob,path,binding,content_utf8,content_identity,create_file_request:{repository_full_name:m.repository,branch:m.branch,path,message:"Reserve exact original C13/K7 source "+source.git_blob+" for run "+String(run.id),content:content_utf8}};
 });
 let admission=null,raw_admission=null;
 if(input.original_successes!==undefined){
  ensure(Array.isArray(input.original_successes)&&input.original_successes.length===5,"Five complete original create_file successes required");
  const entries=input.original_successes.map((s,i)=>{
   const f=files[i],args=s.request,res=s.response;
   ensure(s.tool==="mcp__codex_apps__github_create_file"&&s.source_git_blob===ordered[i],"Exact original tool/source order required");
   ensure(exactKeys(args,["repository_full_name","branch","path","message","content"])&&args.repository_full_name===m.repository&&args.branch===m.branch&&args.path===f.path&&args.content===f.content_utf8,"Exact supported create_file arguments required");
   ensure(res.isError===false&&exactKeys(res.structuredContent,["commit_sha"])&&/^[0-9a-f]{40}$/.test(res.structuredContent.commit_sha),"Only the collected original success response authorizes entry");
   const commit=s.full_creation_commit,fs=commit.files;
   ensure(commit.sha===res.structuredContent.commit_sha&&commit.parents.length===1&&fs.length===1&&fs[0].filename===f.path&&fs[0].status==="added"&&fs[0].sha===f.content_identity.git_blob,"Exact sole-added immutable commit required");
   ensure(s.full_binding_readback_utf8===f.content_utf8,"Exact original binding readback required");
   return{source_git_blob:ordered[i],tool:s.tool,request:{repository_full_name:m.repository,branch:m.branch,path:f.path,content_identity:f.content_identity,sha_argument_supplied:false},response_disposition:"ORIGINAL_SUCCESS_RESULT_COLLECTED",response:{commit_sha:res.structuredContent.commit_sha}};
  });
  admission={schema:policy.current_admission_schema,repository:m.repository,run_id:String(run.id),run_attempt:1,head:run.head_sha,manifest:mid,zero_entry_adoption:policy.pins.adoption,entries};
  ensure(exactKeys(admission,["schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"])&&typeof admission.run_id==="string"&&typeof admission.run_attempt==="number","Exact eight-field outer admission with literal manifest key required");
  raw_admission="<!-- FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1 -->\n"+JSON.stringify(admission,null,2)+"\n<!-- /FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1 -->";
 }
 return{files,admission,raw_admission,repository_mutations_performed:0,native_processes_performed:0};
}
