// Inert Root-only typed renderer. This file performs no network, source entry, or native action.
function renderObservationNineAuthority(input, identityOf){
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
 ensure(Number.isSafeInteger(artifact.id)&&artifact.expired===false&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&artifact.name==="original196-prebadge-observation-cache-and-remaining-nine-current11-artifact-only-"+String(run.id)+"-"+suffix,"Exact pre-entry artifact metadata differs");
 }
 ensure(catalog.sources.length===9&&providers.count===11&&providers.accepted_pairs.length===6&&providers.compiled_proof_providers.length===5&&providers.native_inline_providers.length===0&&providers.donors.length===0,"Observation nine-source/eleven-copy cardinality differs");
 const ordered=["36a6d71bc5b83742319422d6bd15477a94f296ff","b4f36826cdb37d3b13c28c3e3d8c0b4b56934af6","196942d7e5039321c1b00cdd3105b292d8b4b915","cddd907dc1982ad2c5556136a6f52c22d66882cc","ca5a0c76d6a04471f182657c7c69394b79609458","207e263b691dbcfb00fc7d6e1be89e76fd9fb27d","97929bfcc063a1de5e317a6a7d4f9af372fdd22a","fa5a0281118cd7ccbbcf03a4e4481e144da0e73f","1550b8023a09f7e263d906aa4a955ab6b0ed8a6c"];
 ensure(eq(catalog.sources.map(t=>t.source_identity.git_blob),ordered),"Selected source order differs");
 const sr=m.review_evidence.source_review;
 ensure(eq(sr,{"status":"CLOSED_DISTINCT_SOURCE_REVIEWS_NATIVE_PENDING","selected_source_ids":["36a6d71bc5b83742319422d6bd15477a94f296ff","b4f36826cdb37d3b13c28c3e3d8c0b4b56934af6","196942d7e5039321c1b00cdd3105b292d8b4b915","cddd907dc1982ad2c5556136a6f52c22d66882cc","ca5a0c76d6a04471f182657c7c69394b79609458","207e263b691dbcfb00fc7d6e1be89e76fd9fb27d","97929bfcc063a1de5e317a6a7d4f9af372fdd22a","fa5a0281118cd7ccbbcf03a4e4481e144da0e73f","1550b8023a09f7e263d906aa4a955ab6b0ed8a6c"],"cache_four":{"author":{"bytes":4950,"sha256":"08809d834068b418ae1bb7daf333e211cce1bb12273b40167e7ee84f6605282e","git_blob":"886448fe3d948a9142a43f7934bbbba666b77fa4"},"complete_API":{"bytes":1326950,"sha256":"0a2315317371e5a033ba20ec605a68d6c8fb63627d152cf69f5d4dbb8fbc624f","git_blob":"5d305ae0e4016ffd4bdc285d6d3ff12616e807c3"},"peer":{"bytes":7879,"sha256":"ead280871411fce25bda90323bf26e32ac8ca6600f728537f98c9dd3702e52e7","git_blob":"27e7fc94427ead4db201cdd81a563d8d92986034"},"peer_API":{"bytes":620474,"sha256":"96be2ca0e511d05d9b41820e350770bce813463f760cd86f3b918d4142fb641f","git_blob":"7dc391d7ab3907e61002d58230442f40149b845f"},"peer_INDEX":{"bytes":3021,"sha256":"6b730f566422e203cb10e66c18ff07b389bad7018b1e50b4d41096533820244c","git_blob":"e0b62cc820fe8ca91ed9b2045574dd91676bc1e9"}},"unchanged_five":{"source_packet":{"AUTHOR":{"bytes":15496,"sha256":"d2f9c1e8fdd91097b96b765492409113b43ee8c1fd02a84b6f78c178fd57dbfb","git_blob":"76ccf37b12644b49f1f7ec51b2484311fb732a36"},"complete_API":{"bytes":1977356,"sha256":"e8ac14a60791a6b00ef81599bd9b0c770c66440fd78d2757c4bd2422df7a47e0","git_blob":"9a4deeb2ee9f7851ed1b8065ee83d71acc5472a9"},"mandatory_route":{"bytes":3436,"sha256":"b6a8eb95bb597c4da65f62b2d95a906db6c5bb68a4ba5e1e63a7c1bf5ae83873","git_blob":"a1f1d6f3c1c14f39a2546570088ccd1c018bb157"},"INDEX":{"bytes":28030,"sha256":"63dd2666ab173f7d407c4312824236a2bc3f371460d700e57cffa6472caae8bf","git_blob":"cece4a1e09e75347cc6aad781e0554853e90cfba"}},"Root_peer":{"bytes":19613,"sha256":"3b9f5fbf7d065f54a8e59cf56f6f97e56428314be34155cd89bd84baca180757","git_blob":"fca9e4f59953d84d35242bf67305129358432762"},"Environment_peer":{"status":"CLOSED_UNCHANGED_NATIVE_PENDING","peer":{"bytes":13495,"sha256":"342ffb4f8b63fa0ef17f093735b18b714781e54428d28c5cb0fc39736df47b2f","git_blob":"f73994fd15043a2663266f54418be7f4d945a5c5"},"complete_API":{"bytes":765231,"sha256":"ca8473d6ab7954c349529d2e8959acc47b695bf5d6349e1102dafac4e96c622e","git_blob":"a559ef11785455b589d16f09a49e8b6c2d979645"},"INDEX":{"bytes":6011,"sha256":"e1366e224920a8ca368350aa0e16fcff313231e440462f2dfa6a4568381a7b34","git_blob":"ccce6c97e2c7a0f85fa276eaf67a0fa07da3a7fd"}}},"no_new_mathematical_source_bytes":true})&&eq(sr.selected_source_ids,ordered),"Exact closed cache-four and unchanged-five source reviews are required");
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
  ensure(input.original_successes.length===9,"Exactly nine supported original create-file successes required");
  const entries=input.original_successes.map((s,i)=>{
   const f=files[i],args=s.arguments,res=s.original_response;
   ensure(s.tool==="mcp__codex_apps__github_create_file"&&s.source_git_blob===ordered[i],"Original tool/source order differs");
   ensure(eq(Object.keys(args).sort(),["repository_full_name","branch","path","message","content"].sort())&&args.repository_full_name===m.repository&&args.branch===m.branch&&args.path===f.path&&args.content===f.content_utf8,"Original create_file arguments differ");
   ensure(res.isError===false&&eq(Object.keys(res.structuredContent),["commit_sha"])&&/^[0-9a-f]{40}$/.test(res.structuredContent.commit_sha),"Original supported success response required");
   const commit=s.full_creation_commit,fs=commit.files;
   ensure(commit.sha===res.structuredContent.commit_sha&&commit.parents.length===1&&fs.length===1&&fs[0].filename===f.path&&fs[0].status==="added"&&fs[0].sha===f.content_identity.git_blob,"Exact sole-added creation commit required");
   return{source_git_blob:ordered[i],tool:s.tool,request:{repository_full_name:m.repository,branch:m.branch,path:f.path,content_identity:f.content_identity,sha_argument_supplied:false},response_disposition:"ORIGINAL_SUCCESS_RESULT_COLLECTED",response:{commit_sha:res.structuredContent.commit_sha}};
  });
  admission={schema:"FFBA_ROOT_OBSERVATION_CACHE_REMAINING_NINE11_FIRST_ENTRY_ADMISSIONS_V1",repository:m.repository,run_id:String(run.id),run_attempt:1,head:run.head_sha,manifest:mid,entries};
  ensure(eq(Object.keys(admission).sort(),["schema","repository","run_id","run_attempt","head","manifest","entries"].sort())&&typeof admission.run_id==="string"&&Number.isInteger(admission.run_attempt),"Exact current seven-field admission required");
  raw_admission="<!-- FFBA_ROOT_OBSERVATION_CACHE_REMAINING_NINE11_FIRST_ENTRY_ADMISSIONS_V1 -->\n"+JSON.stringify(admission,null,2)+"\n<!-- /FFBA_ROOT_OBSERVATION_CACHE_REMAINING_NINE11_FIRST_ENTRY_ADMISSIONS_V1 -->";
 }
 return{files,admission,raw_admission,repository_mutations_performed:0,native_processes_performed:0};
}
