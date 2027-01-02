// Inert Root-only typed renderer. This file performs no network, source entry, or native action.
function renderQuietGapRepairOneAuthority(input, identityOf){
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
 ensure(m.repository==="taco-jpg/p196-algorithm"&&m.branch==="main"&&m.owner_anchor===8302706624,"Repository/owner differs");
 ensure(Number.isSafeInteger(run.id)&&run.run_attempt===1&&run.status==="in_progress"&&run.event==="push"&&run.head_branch==="main"&&run.repository.full_name===m.repository&&run.path===m.workflow_path,"Actual original run metadata differs");
 ensure(jobs.total_count===1&&jobs.jobs.length===1,"Exactly one original job required");
 const job=jobs.jobs[0];
 ensure(Number.isSafeInteger(job.id)&&job.run_id===run.id&&job.status==="in_progress"&&job.name===m.workflow_job_name&&job.head_sha===run.head_sha,"Actual original job metadata differs");
 for(const [artifact,suffix]of [[probe,"audit-probe"],[context,"initial-context-metadata"]]){
 ensure(Number.isSafeInteger(artifact.id)&&artifact.expired===false&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&artifact.name==="original196-first89-quiet-gap-family-repair-one-source-current16-artifact-only-"+String(run.id)+"-"+suffix,"Exact pre-entry artifact metadata differs");
 }
 ensure(catalog.sources.length===1&&providers.count===16&&providers.accepted_pairs.length===10&&providers.compiled_proof_providers.length===6&&providers.native_inline_providers.length===0&&providers.donors.length===0,"Quiet-gap repair one-source/sixteen-copy cardinality differs");
 const ordered=["0c8571043cc690dde5674659e7744cd3bafd7b57"];
 ensure(eq(catalog.sources.map(t=>t.source_identity.git_blob),ordered),"Selected source order differs");
 const sr=m.review_evidence.source_review;
 ensure(eq(sr,{"status":"CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING","selected_source_ids":["0c8571043cc690dde5674659e7744cd3bafd7b57"],"AUTHOR":{"bytes":3792,"sha256":"fc78a67c1762b6db2e2e7ec233a419ceeab2d1bf36683dca30c36721923379b9","git_blob":"b15025b18c2883960df4293905b7493a54c9625a"},"complete_API":{"bytes":290619,"sha256":"405529675cf6422c8315beeb6e0ef36f4b1b39785357fc34c1acbb694870d10a","git_blob":"35258a45e4d1be4398b4bee1c373076da43ef9ca"},"INDEX":{"bytes":2323,"sha256":"6e3b80befb49a77e7779c5d35ebfa957f6792892a48a639d4c8748a9246869e4","git_blob":"ee45d2adffa19fe1ebc6e0cc286219fd0813190a"},"distinct_peer":{"bytes":4660,"sha256":"6b111835c11d7a7b4447e899a94cb5f4f5f98854960ffbd58c82cc6f1ce90b50","git_blob":"9d046832aea93575becc9c50be4876176f096f5b"},"exact_source_delta":{"bytes":1520,"sha256":"1a64eb60efbe40cabf5224e7e8d573208da66526670616bf963f40a8a0dbed13","git_blob":"eac508107edb01442282b2c822ec8ec3316305e5"},"original_rejection":{"bytes":53642,"sha256":"ed8ebf4ab7b3b780a4bbc15e7fc7132da5169cbbddcd9ccf28540376201ca5b0","git_blob":"53afbe17f02dfe85d1c15b850a050be40ad92130"},"mandatory_prior_whole_API":{"bytes":1259286,"sha256":"71d196dcc896ca4e03cb039ab910a8f3c75868e81aacfcaa9ebbb8fd5daf39dd","git_blob":"c2e6d037aadfd9bb8ee3ca7258ef87bd7cb42727"},"mandatory_prior8route":{"bytes":2033,"sha256":"35c81f4d127a7167823f3292fc2bc8b709d63aaf84e17458522bda49d7ee974b","git_blob":"e892d4125d2b7585eeb90c12631e40fcf55b7d07"},"prior_whole_source_peer":{"git_blob":"91e7378b8c061818bb2386e7c9fa355ca7fdfa7c","bytes":5150,"sha256":"9226a302df5f7c00f118355d0532047f59c5b05fcd0022bf3b280fa5256c7582"},"source_bytes_unchanged_from_closed_repair":true,"all_public_types_preserved":true,"source_native_entries":0})&&eq(sr.selected_source_ids,ordered),"Exact closed measured quiet-gap source repair review is required");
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
  ensure(eq(Object.keys(binding).sort(),expectedKeys.slice().sort())&&typeof binding.run_id==="string"&&Number.isInteger(binding.run_attempt),"Binding field-set or scalar types differ");
  const content=JSON.stringify(binding,null,2)+"\n";
  return{target_index:i+1,path,binding,content_utf8:content,content_identity:identityOf(content)};
 });
 let admission=null,raw_admission=null;
 if(input.original_successes!==undefined){
  ensure(input.original_successes.length===1,"Exactly one supported original create-file success required");
  const entries=input.original_successes.map((s,i)=>{
   const f=files[i],args=s.arguments,res=s.original_response;
   ensure(s.tool==="mcp__codex_apps__github_create_file"&&s.source_git_blob===ordered[i],"Original tool/source order differs");
   ensure(eq(Object.keys(args).sort(),["repository_full_name","branch","path","message","content"].sort())&&args.repository_full_name===m.repository&&args.branch===m.branch&&args.path===f.path&&args.content===f.content_utf8,"Original create_file arguments differ");
   ensure(res.isError===false&&eq(Object.keys(res.structuredContent),["commit_sha"])&&/^[0-9a-f]{40}$/.test(res.structuredContent.commit_sha),"Original supported success response required");
   const commit=s.full_creation_commit,fs=commit.files;
   ensure(commit.sha===res.structuredContent.commit_sha&&commit.parents.length===1&&fs.length===1&&fs[0].filename===f.path&&fs[0].status==="added"&&fs[0].sha===f.content_identity.git_blob,"Exact sole-added creation commit required");
   return{source_git_blob:ordered[i],tool:s.tool,request:{repository_full_name:m.repository,branch:m.branch,path:f.path,content_identity:f.content_identity,sha_argument_supplied:false},response_disposition:"ORIGINAL_SUCCESS_RESULT_COLLECTED",response:{commit_sha:res.structuredContent.commit_sha}};
  });
  admission={schema:"FFBA_ROOT_FIRST89_QUIET_GAP_FAMILY_REPAIR_ONE16_FIRST_ENTRY_ADMISSIONS_V1",repository:m.repository,run_id:String(run.id),run_attempt:1,head:run.head_sha,manifest:mid,entries};
  ensure(eq(Object.keys(admission).sort(),["schema","repository","run_id","run_attempt","head","manifest","entries"].sort())&&typeof admission.run_id==="string"&&Number.isInteger(admission.run_attempt),"Exact current seven-field admission required");
  raw_admission="<!-- FFBA_ROOT_FIRST89_QUIET_GAP_FAMILY_REPAIR_ONE16_FIRST_ENTRY_ADMISSIONS_V1 -->\n"+JSON.stringify(admission,null,2)+"\n<!-- /FFBA_ROOT_FIRST89_QUIET_GAP_FAMILY_REPAIR_ONE16_FIRST_ENTRY_ADMISSIONS_V1 -->";
 }
 return{files,admission,raw_admission,repository_mutations_performed:0,native_processes_performed:0};
}
