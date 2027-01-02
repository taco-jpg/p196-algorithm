// Inert Root-only typed renderer. This file performs no network, source entry, or native action.
function renderPart03FreshOneAuthority(input, identityOf){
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
 ensure(Number.isSafeInteger(artifact.id)&&artifact.expired===false&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&artifact.name==="original196-prebadge-observation-part03-singleton-map-repair-one-source-current14-artifact-only-"+String(run.id)+"-"+suffix,"Exact pre-entry artifact metadata differs");
 }
 ensure(catalog.sources.length===1&&providers.count===14&&providers.accepted_pairs.length===6&&providers.compiled_proof_providers.length===8&&providers.native_inline_providers.length===0&&providers.donors.length===0,"Part03 one-source/fourteen-copy cardinality differs");
 const ordered=["6dbea31e87a0e5b4e0ad9a1078267de82252242c"];
 ensure(eq(catalog.sources.map(t=>t.source_identity.git_blob),ordered),"Selected source order differs");
 const sr=m.review_evidence.source_review;
 ensure(eq(sr,{"status":"CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING","selected_source_ids":["6dbea31e87a0e5b4e0ad9a1078267de82252242c"],"source":{"bytes":188360,"sha256":"0d45c4dcc1590675c5fd3adb923b3a4d3ec5c85d5fc9df4995e6cfeb4b97d86f","git_blob":"6dbea31e87a0e5b4e0ad9a1078267de82252242c"},"author":{"bytes":1762,"sha256":"94fb08fc4fdd87f938da794d783d951f0a10c7beef5dc7f88a1d36bb04f44e71","git_blob":"c64b5f761f0e89675a5ff235ed068b80aac42535"},"complete_author_API":{"bytes":10522,"sha256":"65ddc279671086049f6c08e35d9655cfddec4ae0579f373cca17325275f78892","git_blob":"98c00de88b2355df57ace6edf58c52250dbd3f25"},"peer":{"bytes":4359,"sha256":"3567eded7f7111b140a89d2522db4f12c04db81327ead6514beb032609c0157b","git_blob":"1c9e96c5eac2a1906a40e41203f507921748a988"},"complete_peer_API":{"bytes":1025433,"sha256":"e591ceddc4582985097f90e59756f9670c3f163849dda664a08ca6fe9563edbf","git_blob":"e7e0c82ec0e9a0a372f279217989d5c3873ccf85"},"mandatory_peer_API_route":{"bytes":1602,"sha256":"4b3b2aa423eebad3844704563239cc571b93e3abdb58424f320eaa41be280668","git_blob":"084afcbe1ebaef8f63fa1b097a2e4ca29193643e"},"peer_INDEX":{"bytes":1371,"sha256":"319956b6e1a4c3f666cdfd712c8371ab0ecdb2efe28ac6bf5f0bc44a288c9d11","git_blob":"093571a1e758c17fa05b88a6027ef2eee7e4fcaa"},"exact_delta":{"bytes":3656,"sha256":"f69ed4309665955b9f773ebd3aed1568b680094da5b4613ae53b82a9571c6825","git_blob":"b22c28a5cd8b33bd412d6670d5f15b64079d1f25"},"prior_closed_source_basis":{"status":"CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING","author":{"bytes":7833,"sha256":"f530e7a742497cbbf57718f0bff147a90aa880331d9bb4b9378f8ef8d75a4c33","git_blob":"9ac067fb05579ca793d2ec0d4086dd32a6449026"},"INDEX":{"bytes":3111,"sha256":"d7f607e6b0cf7f5b3abc60952e6c3e945df0a2fe413f80eccd8fe87449a66864","git_blob":"7accb17890359183497c2b62e2e66dab5ba00591"},"mandatory_route":{"bytes":3886,"sha256":"8f55a2d6cabbd710a9f2f673ceb492f5e6ae3ba1ade8307a79fb9837c591afbe","git_blob":"112e23f5e733f4989d48fea378d5910d05e903d0"},"prior_closed_basis":{"status":"CLOSED_NATIVE_PENDING","basis":"CLOSED_PHASE_CACHED_MEMORY_REPAIR","complete_API":{"bytes":1326950,"sha256":"0a2315317371e5a033ba20ec605a68d6c8fb63627d152cf69f5d4dbb8fbc624f","git_blob":"5d305ae0e4016ffd4bdc285d6d3ff12616e807c3"}},"Root_peer":{"bytes":2646,"sha256":"1a1cc3dc1dd8b2982a26a9296b016fa6306b1720f3d0ceee06c6056bbea08503","git_blob":"bdaeef133fb64c030abb3ccb1a5351394de242da"}},"mathematical_review_repeated":false,"native_entries":0})&&eq(sr.selected_source_ids,ordered),"Exact closed local Part03 source review required");
 ensure(eq(m.unentered_original_admissions,[])&&!Object.hasOwn(m,"zero_entry_continuation_policy")&&!Object.hasOwn(m,"global_continuation_entry_prefix")&&m.prior_source_current_disposition==="ONE_FRESH_PART03_SINGLETON_MAP_REPAIR_CURRENT14_FIVE_HELD_CONSUMERS_EXCLUDED","No continuation authority is selected");
 ensure(eq(m.source_selection.fresh_target_indices,[1])&&eq(m.source_selection.continued_target_indices,[])&&eq(catalog.selected_target_dependencies,[])&&catalog.actual_selected_required_union===14&&providers.required_union===14&&providers.unused_providers===0,"Exact one fresh source and copied closure required");
 ensure(eq(catalog.audit_vector,[1])&&eq(catalog.imported_full_type_vector,[1])&&eq(catalog.source_diagnostic_vector,[82])&&catalog.sources[0].entry_kind==="FRESH_ORIGINAL"&&catalog.sources[0].original_catalog_sequence===null&&catalog.sources[0].native_entries_at_preparation===0,"Exact one-type/audit/82-diagnostic contract");
 ensure(!m.excluded_prior_source_ids.includes(ordered[0])&&["f8291b057e50653d58ac3fdbe341bbf3b78de4cc","ca5a0c76d6a04471f182657c7c69394b79609458","207e263b691dbcfb00fc7d6e1be89e76fd9fb27d","97929bfcc063a1de5e317a6a7d4f9af372fdd22a","fa5a0281118cd7ccbbcf03a4e4481e144da0e73f","1550b8023a09f7e263d906aa4a955ab6b0ed8a6c"].every(s=>m.excluded_prior_source_ids.includes(s)),"Consumed predecessor and five held consumer sources remain excluded");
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
  admission={schema:"FFBA_ROOT_OBSERVATION_PART03_SINGLETON_MAP_ONE_CURRENT14_ADMISSIONS_V1",repository:m.repository,run_id:String(run.id),run_attempt:1,head:run.head_sha,manifest:mid,entries};
  ensure(eq(Object.keys(admission).sort(),["schema","repository","run_id","run_attempt","head","manifest","entries"].sort())&&typeof admission.run_id==="string"&&Number.isInteger(admission.run_attempt),"Exact current seven-field admission required");
  raw_admission="<!-- FFBA_ROOT_OBSERVATION_PART03_SINGLETON_MAP_ONE_CURRENT14_ADMISSIONS_V1 -->\n"+JSON.stringify(admission,null,2)+"\n<!-- /FFBA_ROOT_OBSERVATION_PART03_SINGLETON_MAP_ONE_CURRENT14_ADMISSIONS_V1 -->";
 }
 return{files,admission,raw_admission,repository_mutations_performed:0,native_processes_performed:0};
}
