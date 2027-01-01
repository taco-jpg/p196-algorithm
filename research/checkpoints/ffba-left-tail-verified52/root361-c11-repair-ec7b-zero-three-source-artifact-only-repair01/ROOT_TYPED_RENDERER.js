// Inert Root-only typed renderer. This file performs no network, source entry, or native action.
function renderC11Ec7bThreeAuthority(input, identityOf){
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 function canonical(v){if(Array.isArray(v))return v.map(canonical);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])]));return v;}
 const ensure=(test,label)=>{if(!test)throw Error(label);};
 const {prepared_manifest:prepared,manifest:m,manifest_utf8,manifest_identity:mid,catalog,providers,run,jobs,probe,context}=input;
 ensure(typeof identityOf==="function","Exact identity helper required");
 ensure(eq(identityOf(manifest_utf8),mid)&&eq(JSON.parse(manifest_utf8),m),"Frozen manifest bytes or identity differ");
 ensure(m.status==="ROOT_FROZEN_FOR_ONE_EXECUTION","Exact frozen status required");
 const a=JSON.parse(JSON.stringify(prepared)),b=JSON.parse(JSON.stringify(m));
 for(const v of [a,b]){delete v.status;delete v.review_evidence.current_distinct_control_review;delete v.review_evidence.Root_freeze_review;}
 ensure(eq(a,b),"Only the three declared freeze fields may differ");
 ensure(m.repository==="taco-jpg/p196-algorithm"&&m.branch==="main"&&m.owner_anchor===8211901373,"Repository/owner differs");
 ensure(Number.isSafeInteger(run.id)&&run.run_attempt===1&&run.status==="in_progress"&&run.event==="push"&&run.head_branch==="main"&&run.repository.full_name===m.repository&&run.path===m.workflow_path,"Actual original run metadata differs");
 ensure(jobs.total_count===1&&jobs.jobs.length===1,"Exactly one original job required");
 const job=jobs.jobs[0];
 ensure(Number.isSafeInteger(job.id)&&job.run_id===run.id&&job.status==="in_progress"&&job.name===m.workflow_job_name,"Actual original job metadata differs");
 for(const [artifact,suffix]of [[probe,"audit-probe"],[context,"initial-context-metadata"]]){
 ensure(Number.isSafeInteger(artifact.id)&&artifact.expired===false&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&artifact.name==="ffba-c11-repair-ec7b-zero-three-source-artifact-only-repair01-"+String(run.id)+"-"+suffix,"Exact pre-entry artifact metadata differs");
 }
 ensure(catalog.sources.length===3&&providers.count===358&&providers.accepted_pairs.length===334&&providers.compiled_proof_providers.length===24&&providers.donors.length===25,"THREE358 source/provider cardinality differs");
 const ordered=["85dbab3dd2d0ddea6bef02805f3385ab9369b201","ec7b534094dc33b218f272272f234f505a3528c4","247bf8b59737035fcb1b9a6f91862116e817960b"];
 ensure(eq(catalog.sources.map(t=>t.source_identity.git_blob),ordered),"Selected source order differs");
 const zero=m.zero_entry_continuation_policy;
 ensure(typeof input.zero_policy_utf8==="string"&&eq(identityOf(input.zero_policy_utf8),{"bytes":47967,"sha256":"254e4a462e44b8c17f10fe168e8097b04bef6e84b45c2f21abd800ca311f8580","git_blob":"b53a3f01a405e9293104a3573327f2c8ad429027"})&&eq(JSON.parse(input.zero_policy_utf8),zero),"Exact original zero-entry policy required");
 ensure(zero.continued_target_indices.length===1&&zero.continued_target_indices[0]===2&&eq(zero.fresh_target_indices,[1,3])&&zero.source_contracts.length===1&&zero.recursive_continuation===false&&zero.maximum_total_compiler_entries_per_source===1,"Only original ec7b first continuation permitted");
 ensure(eq(m.unentered_original_admissions,zero.source_contracts)&&m.global_continuation_entry_prefix==="research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations","Original file/continuation namespace differs");
 ensure(catalog.selected_target_dependencies.length===0&&eq(catalog.audit_vector,[1,1,2]),"Exactly three independent sources/four audits required");
 const initial=new Map([...providers.accepted_pairs,...providers.compiled_proof_providers].map(p=>[p.module,p])),selected=new Map(catalog.sources.map((t,i)=>[t.module,[i+1,t]]));
 const expectedKeys=["schema","status","repository","branch","run_id","run_attempt","head","workflow_id","workflow_path","job_id","job_name","owner_anchor","claim_marker","manifest","controller","source_catalog","provider_catalog","module","source","ordered_audits","verification_scope","proof_claim","max_original_compiler_entries","probe_artifact","initial_context_artifact","direct_project_dependency_plan","fresh_dependency_policy","excluded_prior_sources","prior_http403_not_resolved_or_retried","root_create_only_file_required","global_entry_path"];
 const files=catalog.sources.map((t,i)=>{
  const plan=t.imports.filter(m=>m.startsWith("P196.")).map(module=>{
   if(initial.has(module)){const p=initial.get(module);return{kind:"COPIED_EXACT_PROVIDER",module,source:p.source,object:p.object};}
   const pair=selected.get(module);ensure(pair&&pair[0]<i+1,"Fresh parent must precede consumer");
   const [target_index,p]=pair;
   return{kind:"PLANNED_EARLIER_FRESH_TARGET",module,source:p.source_identity,target_index,ordered_audits:p.exact_ordered_audit_names,verification_scope:p.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};
  });
  const continued=i===1,contract=continued?zero.source_contracts[0]:null;
  if(continued){ensure(t.source_identity.git_blob===contract.source.git_blob&&contract.original_target_index===2&&contract.current_target_index===2&&t.entry_kind==="EXACT_ORIGINAL_ZERO_ENTRY_FIRST_COMPILATION"&&eq(t.zero_entry_adoption_contract,contract),"Original target2/current target2 contract differs");}
  else{ensure(t.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION"&&t.original_catalog_sequence===null&&!t.zero_entry_adoption_contract,"Fresh target cannot acquire continuation status");}
  ensure(plan.every(p=>p.kind==="COPIED_EXACT_PROVIDER"),"No pending selected dependency belongs to this cohort");
  const path=(continued?m.global_continuation_entry_prefix:m.global_source_entry_prefix)+"/"+t.source_identity.git_blob+".json";
  const binding={schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:m.repository,branch:m.branch,run_id:String(run.id),run_attempt:1,head:run.head_sha,workflow_id:run.workflow_id,workflow_path:m.workflow_path,job_id:job.id,job_name:m.workflow_job_name,owner_anchor:m.owner_anchor,claim_marker:m.claim_marker,manifest:mid,controller:m.controller_identity,source_catalog:m.source_catalog,provider_catalog:m.provider_catalog,module:t.module,source:t.source_identity,ordered_audits:t.exact_ordered_audit_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,max_original_compiler_entries:1,probe_artifact:probe.id,initial_context_artifact:context.id,direct_project_dependency_plan:plan,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",excluded_prior_sources:m.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:path};
  const keys=expectedKeys.slice();
  if(continued){
   ensure(eq(plan,contract.current_dependency_plan)&&eq(plan,[{kind:"COPIED_EXACT_PROVIDER",module:zero.copied_parent_overlay.provider.module,source:zero.copied_parent_overlay.provider.source,object:zero.copied_parent_overlay.provider.object}]),"Current accepted23064 dependency differs");
   ensure(contract.original_global_path===m.global_source_entry_prefix+"/"+t.source_identity.git_blob+".json"&&contract.proposed_once_only_continuation_path===path&&eq(identityOf(contract.original_binding_full_utf8),contract.original_binding_identity),"Original ec7b file bytes or fixed continuation path differs");
   Object.assign(binding,{schema:zero.current_binding_schema,status:"ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT",maximum_total_selected_source_native_entries:1,original_run_authority:{run_id:zero.original_run_id,run_attempt:1,head:zero.original_head,job_id:zero.original_job_id,binding_path:contract.original_global_path,binding_identity:contract.original_binding_identity,binding_commit:contract.original_binding_commit,binding_schema:zero.original_binding_schema,summary_record:contract.original_summary_record,evidence:zero.pins,original_native_entries:0,status:"UNENTERED_BLOCKED"},recursive_continuation:false,original_global_entry_path:contract.original_global_path,continuation_entry_path:path});
   keys.push("maximum_total_selected_source_native_entries","original_run_authority","recursive_continuation","original_global_entry_path","continuation_entry_path");
  }
  ensure(eq(Object.keys(binding).sort(),keys.sort())&&Object.keys(binding).length===(continued?36:31)&&typeof binding.run_id==="string"&&Number.isInteger(binding.run_attempt),"Binding field-set or scalar types differ");
  const content=JSON.stringify(binding,null,2)+"\n";
  return{target_index:i+1,path,binding,content_utf8:content,content_identity:identityOf(content)};
 });
 let admission=null,raw_admission=null;
 if(input.original_successes!==undefined){
  ensure(input.original_successes.length===3,"Exactly three supported original create-file successes required");
  const entries=input.original_successes.map((s,i)=>{
   const f=files[i],args=s.arguments,res=s.original_response;
   ensure(s.tool==="mcp__codex_apps__github_create_file"&&s.source_git_blob===ordered[i],"Original tool/source order differs");
   ensure(eq(Object.keys(args).sort(),["repository_full_name","branch","path","message","content"].sort())&&args.repository_full_name===m.repository&&args.branch===m.branch&&args.path===f.path&&args.content===f.content_utf8,"Original create_file arguments differ");
   ensure(res.isError===false&&eq(Object.keys(res.structuredContent),["commit_sha"])&&/^[0-9a-f]{40}$/.test(res.structuredContent.commit_sha),"Original supported success response required");
   const commit=s.full_creation_commit,fs=commit.files;
   ensure(commit.sha===res.structuredContent.commit_sha&&commit.parents.length===1&&fs.length===1&&fs[0].filename===f.path&&fs[0].status==="added"&&fs[0].sha===f.content_identity.git_blob,"Exact sole-added creation commit required");
   return{source_git_blob:ordered[i],tool:s.tool,request:{repository_full_name:m.repository,branch:m.branch,path:f.path,content_identity:f.content_identity,sha_argument_supplied:false},response_disposition:"ORIGINAL_SUCCESS_RESULT_COLLECTED",response:{commit_sha:res.structuredContent.commit_sha}};
  });
  admission={schema:zero.current_admission_schema,repository:m.repository,run_id:String(run.id),run_attempt:1,head:run.head_sha,manifest:mid,zero_entry_adoption:zero.pins.adoption,entries};
  ensure(eq(Object.keys(admission).sort(),["schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"].sort())&&typeof admission.run_id==="string"&&Number.isInteger(admission.run_attempt),"Exact current eight-field admission required");
  raw_admission="<!-- FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1 -->\n"+JSON.stringify(admission,null,2)+"\n<!-- /FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1 -->";
 }
 return{files,admission,raw_admission,repository_mutations_performed:0,native_processes_performed:0};
}
