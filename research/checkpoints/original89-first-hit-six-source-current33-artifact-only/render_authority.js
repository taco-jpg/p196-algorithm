// Inert Root-only typed renderer. This file performs no network, source entry, or native action.
function renderLiteral89SixAuthority(input, identityOf){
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
 ensure(Number.isSafeInteger(artifact.id)&&artifact.expired===false&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&artifact.name==="original89-first-hit-six-source-current33-artifact-only-"+String(run.id)+"-"+suffix,"Exact pre-entry artifact metadata differs");
 }
 ensure(catalog.sources.length===6&&providers.count===33&&providers.accepted_pairs.length===12&&providers.compiled_proof_providers.length===21&&providers.native_inline_providers.length===0&&providers.donors.length===0,"Literal89 six-source/thirty-three-copy cardinality differs");
 const ordered=["b8793e9fed75c86dab6dc105d5de0cca80a4bb6e","c842eb7d70e36df9323422fc58bc3d663440352f","b37e9c8f027c62caea1303e2ff60627435e086c9","317723ae45bcec0ee9ad1ebca71a80f36ed19e46","8509c9be71558534f3da646b2010ff8261c9d106","0e83e3138abd098a9586d01fefed7f1e11720399"];
 ensure(eq(catalog.sources.map(t=>t.source_identity.git_blob),ordered),"Selected source order differs");
 const sr=m.review_evidence.source_review;
 const exactSourceReview={"status":"SIX_EXACT_SOURCES_DISTINCT_COMPLETE_REVIEWS_CLOSED_NATIVE_PENDING","selected_source_ids":["b8793e9fed75c86dab6dc105d5de0cca80a4bb6e","c842eb7d70e36df9323422fc58bc3d663440352f","b37e9c8f027c62caea1303e2ff60627435e086c9","317723ae45bcec0ee9ad1ebca71a80f36ed19e46","8509c9be71558534f3da646b2010ff8261c9d106","0e83e3138abd098a9586d01fefed7f1e11720399"],"rows":[{"source":{"bytes":12230,"sha256":"c1b7ce979aebd405a3e94cc9abb94f1e69c49f6e41cd221dc53af584480a07bc","git_blob":"b8793e9fed75c86dab6dc105d5de0cca80a4bb6e"},"peer":{"bytes":4046,"sha256":"0a5cf7f85b18ead5695e25ba144e4963dacb44c6e04120cfa4967bb394f63c24","git_blob":"3e98c9d14c78719762bda14218260330d8984fd3"},"status":"CLOSED_DISTINCT_SOURCE_API_REVIEW_NATIVE_PENDING","reviewer":"B581","author":"B537"},{"source":{"bytes":4285,"sha256":"d0faf2bb5c56c7097e109c1d41c225619c9a8fc9de203115863c181ef5f68de0","git_blob":"c842eb7d70e36df9323422fc58bc3d663440352f"},"peer":{"bytes":3433,"sha256":"eec39e484219e18920599eba8fbee84037e8f85f0c77f42da41f95fa0f1d22e3","git_blob":"5fafdf34d432e9a15d6b4f08b2bc990c8d9f0d97"},"status":"SOURCE_REVIEW_CLOSED_NATIVE_PENDING","reviewer":"Root","author":"B581"},{"source":{"bytes":661447,"sha256":"d2563ed46c81e6232a7a7f57e9567bd86f75b7e3792e13c458c768196b78730b","git_blob":"b37e9c8f027c62caea1303e2ff60627435e086c9"},"peer":{"bytes":21399,"sha256":"c1590369ae12ebc1cda628ca0a5ce6683cdf0de45af30a0d03dce42e731c4841","git_blob":"1b9ff6654980380c5876141d083e6739852d1416"},"status":"CLOSED_DISTINCT_SOURCE_API_REVIEW_NATIVE_PENDING","reviewer":"B581","author":"B537"},{"source":{"bytes":223508,"sha256":"22bd2aa8487af1d1d9a00375b35d8caf8d738d2830ac19ebad0988bbb88f0a41","git_blob":"317723ae45bcec0ee9ad1ebca71a80f36ed19e46"},"peer":{"bytes":21399,"sha256":"c1590369ae12ebc1cda628ca0a5ce6683cdf0de45af30a0d03dce42e731c4841","git_blob":"1b9ff6654980380c5876141d083e6739852d1416"},"status":"CLOSED_DISTINCT_SOURCE_API_REVIEW_NATIVE_PENDING","reviewer":"B581","author":"B537"},{"source":{"bytes":78253,"sha256":"b35930954a5e4558af5b01aa9d235a7e04ce8c6e719fae39f9a45975030ea922","git_blob":"8509c9be71558534f3da646b2010ff8261c9d106"},"peer":{"bytes":21399,"sha256":"c1590369ae12ebc1cda628ca0a5ce6683cdf0de45af30a0d03dce42e731c4841","git_blob":"1b9ff6654980380c5876141d083e6739852d1416"},"status":"CLOSED_DISTINCT_SOURCE_API_REVIEW_NATIVE_PENDING","reviewer":"B581","author":"B537"},{"source":{"bytes":45170,"sha256":"dc65a7cb978ad8be98d40e23bf7b69fcad0db577f3ebd7e6776d5676abfb0a54","git_blob":"0e83e3138abd098a9586d01fefed7f1e11720399"},"peer":{"bytes":21399,"sha256":"c1590369ae12ebc1cda628ca0a5ce6683cdf0de45af30a0d03dce42e731c4841","git_blob":"1b9ff6654980380c5876141d083e6739852d1416"},"status":"CLOSED_DISTINCT_SOURCE_API_REVIEW_NATIVE_PENDING","reviewer":"B581","author":"B537"}],"whole_cover_API":{"bytes":4722833,"sha256":"66c0e9491e8145a2fdb54c1d5e777562457684c72aeadf608ba1053a067bbc5d","git_blob":"42067a110faef37cf6e40ec975d1a70093ee0c39"},"whole_cover_route":{"bytes":7674,"sha256":"dde350dccdbb8058cbaec1bb2e825d4a97d2c4ab50298ee2433b314034e8d497","git_blob":"f9afb0f33492f03e9930d9d7bd420be5466144a9"},"whole_cover_peer_API":{"bytes":870914,"sha256":"821f7d069688162dc6a2da029070047b7b94ea3147e4a7f95b5a98863e3e43a1","git_blob":"a6db4e8250ae7643d11ba024eb534fc93fd44602"},"namespace_audit":{"bytes":11481,"sha256":"a2279bf077af4d601361dd5139624401c7e9e6906407ebd9a98292c7323e1c8d","git_blob":"c0329a64cc6ec76aa14a77bf6bc687f65834ff34"}};
 ensure(eq(sr,exactSourceReview),"Exact six-source distinct review map is required");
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
  ensure(input.original_successes.length===6,"Exactly six supported original create-file successes required");
  const entries=input.original_successes.map((s,i)=>{
   const f=files[i],args=s.arguments,res=s.original_response;
   ensure(s.tool==="mcp__codex_apps__github_create_file"&&s.source_git_blob===ordered[i],"Original tool/source order differs");
   ensure(eq(Object.keys(args).sort(),["repository_full_name","branch","path","message","content"].sort())&&args.repository_full_name===m.repository&&args.branch===m.branch&&args.path===f.path&&args.content===f.content_utf8,"Original create_file arguments differ");
   ensure(res.isError===false&&eq(Object.keys(res.structuredContent),["commit_sha"])&&/^[0-9a-f]{40}$/.test(res.structuredContent.commit_sha),"Original supported success response required");
   const commit=s.full_creation_commit,fs=commit.files;
   ensure(commit.sha===res.structuredContent.commit_sha&&commit.parents.length===1&&fs.length===1&&fs[0].filename===f.path&&fs[0].status==="added"&&fs[0].sha===f.content_identity.git_blob,"Exact sole-added creation commit required");
   return{source_git_blob:ordered[i],tool:s.tool,request:{repository_full_name:m.repository,branch:m.branch,path:f.path,content_identity:f.content_identity,sha_argument_supplied:false},response_disposition:"ORIGINAL_SUCCESS_RESULT_COLLECTED",response:{commit_sha:res.structuredContent.commit_sha}};
  });
  admission={schema:"FFBA_ROOT_LITERAL89_SIX_CURRENT33_FIRST_ENTRY_ADMISSIONS_V1",repository:m.repository,run_id:String(run.id),run_attempt:1,head:run.head_sha,manifest:mid,entries};
  ensure(eq(Object.keys(admission).sort(),["schema","repository","run_id","run_attempt","head","manifest","entries"].sort())&&typeof admission.run_id==="string"&&Number.isInteger(admission.run_attempt),"Exact current seven-field admission required");
  raw_admission="<!-- FFBA_ROOT_LITERAL89_SIX_CURRENT33_FIRST_ENTRY_ADMISSIONS_V1 -->\n"+JSON.stringify(admission,null,2)+"\n<!-- /FFBA_ROOT_LITERAL89_SIX_CURRENT33_FIRST_ENTRY_ADMISSIONS_V1 -->";
 }
 return{files,admission,raw_admission,repository_mutations_performed:0,native_processes_performed:0};
}
