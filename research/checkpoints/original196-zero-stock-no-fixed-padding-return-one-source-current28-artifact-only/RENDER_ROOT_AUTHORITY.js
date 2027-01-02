// Inert Root-only typed renderer. This file performs no network, source entry, or native action.
function renderZeroStockOneAuthority(input, identityOf){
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
 ensure(m.repository==="taco-jpg/p196-algorithm"&&m.branch==="main"&&m.owner_anchor===8308936759,"Repository/owner differs");
 ensure(Number.isSafeInteger(run.id)&&run.run_attempt===1&&run.status==="in_progress"&&run.event==="push"&&run.head_branch==="main"&&run.repository.full_name===m.repository&&run.path===m.workflow_path,"Actual original run metadata differs");
 ensure(jobs.total_count===1&&jobs.jobs.length===1,"Exactly one original job required");
 const job=jobs.jobs[0];
 ensure(Number.isSafeInteger(job.id)&&job.run_id===run.id&&job.status==="in_progress"&&job.name===m.workflow_job_name&&job.head_sha===run.head_sha,"Actual original job metadata differs");
 for(const [artifact,suffix]of [[probe,"audit-probe"],[context,"initial-context-metadata"]]){
 ensure(Number.isSafeInteger(artifact.id)&&artifact.expired===false&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&artifact.name==="original196-zero-stock-no-fixed-padding-return-one-source-current28-artifact-only-"+String(run.id)+"-"+suffix,"Exact pre-entry artifact metadata differs");
 }
 ensure(catalog.sources.length===1&&providers.count===28&&providers.accepted_pairs.length===12&&providers.compiled_proof_providers.length===16&&providers.native_inline_providers.length===0&&providers.donors.length===0,"Zero-stock one-source/twenty-eight-copy cardinality differs");
 const ordered=["cadb9a7538955e6bcd71ab9bcd374d26ff736902"];
 ensure(eq(catalog.sources.map(t=>t.source_identity.git_blob),ordered),"Selected source order differs");
 const sr=m.review_evidence.source_review;
 const exactSourceReview={"status":"ZERO_STOCK_ONE_CURRENT28_DISTINCT_SOURCE_API_REVIEW_CLOSED_NATIVE_PENDING","selected_source_ids":["cadb9a7538955e6bcd71ab9bcd374d26ff736902"],"rows":[{"source":{"bytes":11214,"sha256":"afa0d3d149e5f4fe4be53d97bfc5fd1d90352ac7463c5eae4676ed5156dc441e","git_blob":"cadb9a7538955e6bcd71ab9bcd374d26ff736902"},"driver":{"bytes":1464,"sha256":"a1438a4afc91c249f70b9721ae8ecc61293a748b184d4007681beab8c84cdade","git_blob":"ef18f64f9cca88fb06fdc6fac03540f04ccc39fe"},"status":"CLOSED_DISTINCT_SOURCE_API_REVIEW_NATIVE_PENDING","peer":{"bytes":8681,"sha256":"2c226ba4465d9be6e2e2e2e450665d929f9489b471a58c97b2a06ecbffdc0d1b","git_blob":"1f86b8b2323d87af1cbeb189f3734b45eb0dc0c8"},"complete_peer_API":{"bytes":180860,"sha256":"1f6e5b33e4c7e533df2148bc9f44d71b57212ad7fa2bf1a580a9b29e52004595","git_blob":"400509f6acc0b5543b1152d7b3e9ae4a4e0a3bd7"},"peer_INDEX":{"bytes":2185,"sha256":"cda17cefbbdc22fab0a520a0f659b809c6c89ae916777d5606cd6191de85eb2f","git_blob":"d9fca70d3fb338ed96830975ea8ffbfbc6db5b1d"},"AUTHOR":{"bytes":5448,"sha256":"b8525a6661e1d5d60d5ee894409f3bbca3a91af7079b5275560b72b24d11af78","git_blob":"775a20671a57918490e3b5f59f7a7e0be8b784e8"},"complete_source_API":{"bytes":300135,"sha256":"fb3f463728e19b385aa0857506c9ed0ff0f1dcce0945a56d897afbebe0d095f6","git_blob":"5f01a73d86deca320ed4d87990b45b28d2aefb2d"},"source_INDEX":{"bytes":2344,"sha256":"6a3536484db42e7d2fc2141dfaecd9a3b7209f92c1f3080e56933b23559aa754","git_blob":"31faa4e59e4eb152b95a64d8cde09737cf0dc73e"},"mandatory_defining_owner_bank":{"input":"19fc91ddce2a00e2eb54a1b72b1f6e9250980ebd","complete_api":"0946ab2f8f4567896b0ff0de7ca7bafc8733c992","route":"923768635e521a686ad7f0ff6bf3203e44bf97a8","purpose":"Full defining owners only. NineOutputPortGrammar is not imported or installed by this source."},"native_entries_at_preparation":0}],"parent_qualification":{"exact_copied_union":28,"historical_original32":{"bytes":90686,"sha256":"33245353331e5662139455ac5c493143023f9bc2598fe150dd03adb05f0c30d9","git_blob":"05656700bce0b19fd0e3e84049370c7f7e73ff54"},"accepted_cap_original":{"bytes":64777,"sha256":"3262de05ef286a347eb8318322e4f1e75ea5f123fbdc8516538747bf9e130c06","git_blob":"683d5095f12f99d5506214aff6f98748b50b663d"},"accepted_cap_adoption":{"bytes":14895,"sha256":"9f9f324f51c6ab2673a272c73be9a7aa8d53ed04e3d3cde9b2db7eed0fea3576","git_blob":"2495ac0de1a1bb2739ce282ada62bacaf299458f"},"accepted_cap_physical":{"bytes":3649,"sha256":"04bc7bde32c4b9c5e813df53aaf51842d47d34ff432aa9ceecec6d6c038380a2","git_blob":"a13ebed903fe8b4909894febf65085b020162aa0"},"cap_copy_helper_API":{"bytes":4695,"sha256":"c9546130832aa7cc5b90a98d6e41defbf22d7c8c3b3192a02e8e640808d49ad6","git_blob":"2f4cdeaa1750b915edef9ee1c596126b636c6c41"},"same_run":"No selected dependency edges. The sole project import is the exact accepted copied QuietGapCompleteCaps0692.","selected_required_union":19,"retained_unused":9},"original_owners_preserved":true,"scope":"Central-zero persistence under original stepWord and no return among the forty-five nine-stock cap languages before contact. No all-time inverse-history cutoff, scalar-cap return exclusion, literal196 membership or safety claim."};
 ensure(eq(sr,exactSourceReview),"Exact singleton distinct review map is required");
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
  admission={schema:"FFBA_ROOT_ZERO_STOCK_ONE_CURRENT28_FIRST_ENTRY_ADMISSIONS_V1",repository:m.repository,run_id:String(run.id),run_attempt:1,head:run.head_sha,manifest:mid,entries};
  ensure(eq(Object.keys(admission).sort(),["schema","repository","run_id","run_attempt","head","manifest","entries"].sort())&&typeof admission.run_id==="string"&&Number.isInteger(admission.run_attempt),"Exact current seven-field admission required");
  raw_admission="<!-- FFBA_ROOT_ZERO_STOCK_ONE_CURRENT28_FIRST_ENTRY_ADMISSIONS_V1 -->\n"+JSON.stringify(admission,null,2)+"\n<!-- /FFBA_ROOT_ZERO_STOCK_ONE_CURRENT28_FIRST_ENTRY_ADMISSIONS_V1 -->";
 }
 return{files,admission,raw_admission,repository_mutations_performed:0,native_processes_performed:0};
}
