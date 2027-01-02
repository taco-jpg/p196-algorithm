// Inert Root-only typed renderer. This file performs no network, source entry, or native action.
function renderOriginal196HistoryFourCurrent23Authority(input, identityOf){
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 function canonical(v){if(Array.isArray(v))return v.map(canonical);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])]));return v;}
 const ensure=(test,label)=>{if(!test)throw Error(label);};
 const {prepared_manifest:prepared,manifest:m,manifest_utf8,manifest_identity:mid,catalog,providers,run,jobs,probe,context}=input;
 ensure(typeof identityOf==="function","Exact identity helper required");
 ensure(eq(identityOf(manifest_utf8),mid)&&eq(JSON.parse(manifest_utf8),m),"Frozen manifest bytes or identity differ");
 ensure(typeof input.catalog_utf8==="string"&&typeof input.provider_catalog_utf8==="string"&&eq(identityOf(input.catalog_utf8),m.source_catalog)&&eq(identityOf(input.provider_catalog_utf8),m.provider_catalog)&&eq(JSON.parse(input.catalog_utf8),catalog)&&eq(JSON.parse(input.provider_catalog_utf8),providers),"Exact source/provider catalog bytes required");
 ensure(m.status==="ROOT_FROZEN_FOR_ONE_EXECUTION","Exact frozen status required");
 const a=JSON.parse(JSON.stringify(prepared)),b=JSON.parse(JSON.stringify(m));
 for(const v of [a,b]){delete v.status;delete v.review_evidence.current_distinct_control_review;delete v.review_evidence.Root_freeze_review;}
 ensure(eq(a,b),"Only the three declared freeze fields may differ");
 ensure(m.repository==="taco-jpg/p196-algorithm"&&m.branch==="main"&&m.owner_anchor===8297535583,"Repository/owner differs");
 ensure(Number.isSafeInteger(run.id)&&run.run_attempt===1&&run.status==="in_progress"&&run.event==="push"&&run.head_branch==="main"&&run.repository.full_name===m.repository&&run.path===m.workflow_path,"Actual original run metadata differs");
 ensure(jobs.total_count===1&&jobs.jobs.length===1,"Exactly one original job required");
 const job=jobs.jobs[0];
 ensure(Number.isSafeInteger(job.id)&&job.run_id===run.id&&job.status==="in_progress"&&job.name===m.workflow_job_name&&job.head_sha===run.head_sha,"Actual original job metadata differs");
 for(const [artifact,suffix]of [[probe,"audit-probe"],[context,"initial-context-metadata"]]){
 ensure(Number.isSafeInteger(artifact.id)&&artifact.expired===false&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&artifact.name==="original196-history-obstructions-four-source-current23-artifact-only-"+String(run.id)+"-"+suffix,"Exact pre-entry artifact metadata differs");
 }
 ensure(catalog.sources.length===4&&providers.count===23&&providers.accepted_pairs.length===12&&providers.compiled_proof_providers.length===11&&providers.native_inline_providers.length===0&&providers.donors.length===0,"Original196 four-subject/twenty-three-copy cardinality differs");
 const ordered=["8caeee1750a4a215143583713f785010618b5e02","8cc71805ad7009bd698a8f78d9960bd8eceff325","ee5198cc2dae7b14bb2b6075bf717bf83cae8238","b832173d2245d747840f2706c2589c1295170d18"];
 ensure(eq(catalog.sources.map(t=>t.source_identity.git_blob),ordered),"Selected source order differs");
 ensure(eq(m.unentered_original_admissions,[])&&eq(m.zero_entry_continuation_policy,{})&&m.prior_source_current_disposition==="FOUR_FRESH_HISTORY_OBSTRUCTIONS_ALL_OLD_DRAFTS_UNSELECTED","Only four fresh history sources are authorized");
 ensure(m.excluded_prior_source_ids.includes("bb74ce90df3360b483ac3db167bcdabd4175ba3e")&&m.excluded_prior_source_ids.includes("ca2bc2ba5d45e0abe14dbc5e2faecd9f9dfc78df")&&m.excluded_prior_source_ids.includes("f3a427d6ce67df47a97ba017262a57f2b4ae0703")&&m.excluded_prior_source_ids.includes("e8a024aa48c4b31741c0ecfbd69d05a3580af427")&&ordered.every(x=>!m.excluded_prior_source_ids.includes(x)),"Consumed timeout source remains excluded");
 ensure(eq(catalog.audit_vector,[1,10,7,2])&&eq(catalog.selected_target_dependencies,[{"consumer_index":4,"provider_index":3,"module":"P196.OriginalCountObserver.HistoryTenBadSafeAncestry","source":{"bytes":44999,"sha256":"f3248fd301d8540ac8c0810a1b92e336f58c3bc0410ec9ebfcd5270d39b1da50","git_blob":"ee5198cc2dae7b14bb2b6075bf717bf83cae8238"},"required_status":"REQUIRE_FULL_PASS"},{"consumer_index":4,"provider_index":2,"module":"P196.OriginalCountObserver.HistoryTenBadSingleton","source":{"bytes":56965,"sha256":"06a5e62f18d964f07f02b7d42ba02688274da11cf624195900ba5cb2510fa5d0","git_blob":"8cc71805ad7009bd698a8f78d9960bd8eceff325"},"required_status":"REQUIRE_FULL_PASS"}])&&catalog.actual_selected_required_union===23,"Exact copied dependency and audit scope differs");
 const initial=new Map([...providers.accepted_pairs,...providers.compiled_proof_providers].map(p=>[p.module,p])),selected=new Map(catalog.sources.map((t,i)=>[t.module,[i+1,t]]));
 const expectedKeys=["schema","status","repository","branch","run_id","run_attempt","head","workflow_id","workflow_path","job_id","job_name","owner_anchor","claim_marker","manifest","controller","source_catalog","provider_catalog","module","source","ordered_audits","verification_scope","proof_claim","max_original_compiler_entries","probe_artifact","initial_context_artifact","direct_project_dependency_plan","fresh_dependency_policy","excluded_prior_sources","prior_http403_not_resolved_or_retried","root_create_only_file_required","global_entry_path"];
 const files=catalog.sources.map((t,i)=>{
  const plan=t.imports.filter(m=>m.startsWith("P196.")).map(module=>{
   if(initial.has(module)){const p=initial.get(module);return{kind:"COPIED_EXACT_PROVIDER",module,source:p.source,object:p.object};}
   const pair=selected.get(module);ensure(pair&&pair[0]<i+1,"Fresh parent must precede consumer");
   const [target_index,p]=pair;
   return{kind:"PLANNED_EARLIER_FRESH_TARGET",module,source:p.source_identity,target_index,ordered_audits:p.exact_ordered_audit_names,verification_scope:p.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};
  });
  const path=m.global_source_entry_prefix+"/"+t.source_identity.git_blob+".json";
  const binding={schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:m.repository,branch:m.branch,run_id:String(run.id),run_attempt:1,head:run.head_sha,workflow_id:run.workflow_id,workflow_path:m.workflow_path,job_id:job.id,job_name:m.workflow_job_name,owner_anchor:m.owner_anchor,claim_marker:m.claim_marker,manifest:mid,controller:m.controller_identity,source_catalog:m.source_catalog,provider_catalog:m.provider_catalog,module:t.module,source:t.source_identity,ordered_audits:t.exact_ordered_audit_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,max_original_compiler_entries:1,probe_artifact:probe.id,initial_context_artifact:context.id,direct_project_dependency_plan:plan,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",excluded_prior_sources:m.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:path};
  let keys=expectedKeys.slice();
  ensure(eq(Object.keys(binding).sort(),keys.sort())&&typeof binding.run_id==="string"&&Number.isInteger(binding.run_attempt),"Binding field-set or scalar types differ");
  const content=JSON.stringify(binding,null,2)+"\n";
  return{target_index:i+1,path,binding,content_utf8:content,content_identity:identityOf(content)};
 });
 let admission=null,raw_admission=null;
 if(input.original_successes!==undefined){
  ensure(input.original_successes.length===4,"Exactly four supported original create-file successes required");
  const entries=input.original_successes.map((s,i)=>{
   const f=files[i],args=s.arguments,res=s.original_response;
   ensure(s.tool==="mcp__codex_apps__github_create_file"&&s.source_git_blob===ordered[i],"Original tool/source order differs");
   ensure(eq(Object.keys(args).sort(),["repository_full_name","branch","path","message","content"].sort())&&args.repository_full_name===m.repository&&args.branch===m.branch&&args.path===f.path&&args.content===f.content_utf8,"Original create_file arguments differ");
   ensure(res.isError===false&&eq(Object.keys(res.structuredContent),["commit_sha"])&&/^[0-9a-f]{40}$/.test(res.structuredContent.commit_sha),"Original supported success response required");
   const commit=s.full_creation_commit,fs=commit.files;
   ensure(commit.sha===res.structuredContent.commit_sha&&commit.parents.length===1&&fs.length===1&&fs[0].filename===f.path&&fs[0].status==="added"&&fs[0].sha===f.content_identity.git_blob,"Exact sole-added creation commit required");
   return{source_git_blob:ordered[i],tool:s.tool,request:{repository_full_name:m.repository,branch:m.branch,path:f.path,content_identity:f.content_identity,sha_argument_supplied:false},response_disposition:"ORIGINAL_SUCCESS_RESULT_COLLECTED",response:{commit_sha:res.structuredContent.commit_sha}};
  });
  admission={schema:"FFBA_ROOT_HISTORY_OBSTRUCTIONS_FOUR_CURRENT23_ADMISSIONS_V1",repository:m.repository,run_id:String(run.id),run_attempt:1,head:run.head_sha,manifest:mid,entries};
  ensure(eq(Object.keys(admission).sort(),["schema","repository","run_id","run_attempt","head","manifest","entries"].sort())&&typeof admission.run_id==="string"&&Number.isInteger(admission.run_attempt),"Exact current seven-field admission required");
  raw_admission="<!-- FFBA_ROOT_HISTORY_OBSTRUCTIONS_FOUR_CURRENT23_ADMISSIONS_V1 -->\n"+JSON.stringify(admission,null,2)+"\n<!-- /FFBA_ROOT_HISTORY_OBSTRUCTIONS_FOUR_CURRENT23_ADMISSIONS_V1 -->";
 }
 return{files,admission,raw_admission,repository_mutations_performed:0,native_processes_performed:0};
}
