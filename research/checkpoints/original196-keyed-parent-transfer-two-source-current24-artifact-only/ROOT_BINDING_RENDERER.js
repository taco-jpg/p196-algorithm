// Inert Root-only typed renderer. This file performs no network, source entry, or native action.
function renderKeyedParentTransferCurrent24Authority(input, identityOf){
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
 ensure(Number.isSafeInteger(artifact.id)&&artifact.expired===false&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&artifact.name==="original196-keyed-parent-transfer-two-source-current24-artifact-only-"+String(run.id)+"-"+suffix,"Exact pre-entry artifact metadata differs");
 }
 ensure(catalog.sources.length===2&&providers.count===24&&providers.required_union===24&&providers.unused_providers===0&&providers.accepted_pairs.length===12&&providers.compiled_proof_providers.length===12&&providers.native_inline_providers.length===0&&providers.donors.length===0,"Two-target/twenty-four-copy cardinality differs");
 const ordered=["b87bf2295d6699bb25c02b38ec8797bf7e65a0c7","aecf4ae822a0ea138b69edf5a200a7fd7faf906f"];
 ensure(eq(catalog.sources.map(t=>t.source_identity.git_blob),ordered),"Selected source order differs");
 const policy=m.zero_entry_continuation_policy;
 ensure(eq(identityOf(JSON.stringify(policy,null,2)+"\n"),m.zero_entry_continuation_policy_identity),"Exact complete continuation policy bytes differ");
 ensure(eq(m.unentered_original_admissions,[ordered[0]])&&policy.schema==="P196_KEYED_PARENT_TRANSFER_FIRST_ZERO_ENTRY_CONTINUATION_POLICY_V1"&&m.prior_source_current_disposition==="ONE_HELD_FIRST_CONTINUATION_ONE_FRESH_KEYED_PARENT_CURRENT24","Only the exact b87 first continuation is authorized");
 ensure(policy.original_run_id==="53283685511"&&policy.original_job_id===165011984683&&policy.original_head==="55fa76a2556c709dba96e6b2e8afb466269c87b0"&&eq(policy.original_terminal_statuses,["PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS","IMPORTED_AXIOM_AUDIT_REJECTED","UNENTERED_BLOCKED","UNENTERED_BLOCKED"])&&eq(policy.original_invocation_vector,[1,1,0,0])&&eq(policy.original_binding_field_counts,[31,31,36,31])&&policy.original_admission_accepted===true&&policy.original_admission_failure===null,"Original PASS/rejected/blocked/blocked disposition differs");
 ensure(policy.source_contracts.length===1&&eq(policy.source_contracts.map(c=>c.source.git_blob),[ordered[0]])&&eq(policy.current_source_catalog,m.source_catalog)&&eq(policy.current_copy_base,m.provider_catalog)&&policy.current_context_count===24&&policy.maximum_continuation_claims_per_source===1&&policy.maximum_total_compiler_entries_per_source===1&&!policy.recursive_continuation&&!policy.old_run_retry&&policy.old_global_file_overwrites===0,"Exact original-source continuation policy differs");
 ensure(String(run.id)!==policy.original_run_id&&run.head_sha!==policy.original_head&&eq(m.source_selection.continued_target_indices,[1])&&eq(m.source_selection.fresh_target_indices,[2]),"Current continuation must be a distinct one-entry run");
 ensure(ordered.every(source=>!m.excluded_prior_source_ids.includes(source))&&["8caeee1750a4a215143583713f785010618b5e02","8cc71805ad7009bd698a8f78d9960bd8eceff325","08a08efcb18dd68cc75d03d783bac603433e2f53","f66276ad5134aef8292251d85c426f079b8e161d","ee5198cc2dae7b14bb2b6075bf717bf83cae8238","b832173d2245d747840f2706c2589c1295170d18"].every(source=>m.excluded_prior_source_ids.includes(source)),"Consumed originals, accepted copies and already-held b832 remain excluded");
 ensure(eq(catalog.audit_vector,[5,3])&&eq(catalog.full_imported_type_vector,[6,4])&&eq(catalog.sources.map(t=>t.diagnostics.lines.length),[0,0])&&eq(catalog.selected_target_dependencies,policy.current_same_run_edges)&&catalog.selected_target_dependencies.length===1&&catalog.actual_selected_required_union===24,"Exact copied union, selected edge and public driver scope differ");
 const sr=m.review_evidence.source_review;
 ensure(sr.status==="CLOSED_DISTINCT_SOURCE_REVIEWS"&&eq(sr.peers,[{"bytes":8431,"sha256":"5cf3d288f209e209a88f3ddb1ee4861410cd0d9f8b80b89fc8897df92d516e59","git_blob":"ce7f796fb13de62c9f087ab9a0e136556bc16e39"},{"bytes":1351,"sha256":"313d59dedf92b797b1f71362a2862b83cb3c0142853b7eeeea0750206ebd1cbe","git_blob":"c5aad647f3fb00c31587fb0d2f4cb6256d1a1c3d"}])&&eq(sr.selected_source_ids,ordered),"Exact closed source-peer sequence required");
 const initial=new Map([...providers.accepted_pairs,...providers.compiled_proof_providers].map(p=>[p.module,p])),selected=new Map(catalog.sources.map((t,i)=>[t.module,[i+1,t]]));
 const expectedKeys=["schema","status","repository","branch","run_id","run_attempt","head","workflow_id","workflow_path","job_id","job_name","owner_anchor","claim_marker","manifest","controller","source_catalog","provider_catalog","module","source","ordered_audits","verification_scope","proof_claim","max_original_compiler_entries","probe_artifact","initial_context_artifact","direct_project_dependency_plan","fresh_dependency_policy","excluded_prior_sources","prior_http403_not_resolved_or_retried","root_create_only_file_required","global_entry_path"];
 const expectedPlans=[[{"kind":"COPIED_EXACT_PROVIDER","module":"P196.OriginalCountObserver.HistoryTenBadSingleton","source":{"bytes":57447,"sha256":"b62275674b41d0de9649d748e560e5d1c1f19d6f9d4ff3437fd3a1edc4b3ce88","git_blob":"f66276ad5134aef8292251d85c426f079b8e161d"},"object":{"bytes":6054992,"sha256":"458ee9ded1248828ac1edca557cdf00dd667bedf301d0fc16e1585e9295c2a0e","git_blob":"2a990cf7bbf51419ebcf38387a65357113cc663b"}}],[{"kind":"PLANNED_EARLIER_FRESH_TARGET","module":"P196.OriginalCountObserver.SingletonPropagationDepthBoundary","source":{"bytes":9215,"sha256":"d78a1b7cbadd11d7d0d8f35fc87b2755a45e9c8a7539da593662f68b8cf56800","git_blob":"b87bf2295d6699bb25c02b38ec8797bf7e65a0c7"},"target_index":1,"ordered_audits":["P196.OriginalCountObserver.SingletonPropagationDepthBoundary.keyed_same_count_predecessor","P196.OriginalCountObserver.SingletonPropagationDepthBoundary.full_raw_parent_observation","P196.OriginalCountObserver.SingletonPropagationDepthBoundary.counted_singleton_step","P196.OriginalCountObserver.SingletonPropagationDepthBoundary.bad_first_full_fibre_singleton","P196.OriginalCountObserver.SingletonPropagationDepthBoundary.bad_second_full_fibre_singleton"],"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","required_status":"REQUIRE_FULL_PASS","object_resolution":"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}]];
 const files=catalog.sources.map((t,i)=>{
  const plan=t.imports.filter(m=>m.startsWith("P196.")).map(module=>{
   if(initial.has(module)){const p=initial.get(module);return{kind:"COPIED_EXACT_PROVIDER",module,source:p.source,object:p.object};}
   const pair=selected.get(module);ensure(pair&&pair[0]<i+1,"Fresh parent must precede consumer");
   const [target_index,p]=pair;
   return{kind:"PLANNED_EARLIER_FRESH_TARGET",module,source:p.source_identity,target_index,ordered_audits:p.exact_ordered_audit_names,verification_scope:p.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};
  });
  ensure(eq(plan,expectedPlans[i]),"Complete exact current dependency plan differs");
  const continued=i===0;
  const path=(continued?m.global_continuation_entry_prefix:m.global_source_entry_prefix)+"/"+t.source_identity.git_blob+".json";
  const binding={schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:m.repository,branch:m.branch,run_id:String(run.id),run_attempt:1,head:run.head_sha,workflow_id:run.workflow_id,workflow_path:m.workflow_path,job_id:job.id,job_name:m.workflow_job_name,owner_anchor:m.owner_anchor,claim_marker:m.claim_marker,manifest:mid,controller:m.controller_identity,source_catalog:m.source_catalog,provider_catalog:m.provider_catalog,module:t.module,source:t.source_identity,ordered_audits:t.exact_ordered_audit_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,max_original_compiler_entries:1,probe_artifact:probe.id,initial_context_artifact:context.id,direct_project_dependency_plan:plan,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",excluded_prior_sources:m.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:path};
  let keys=expectedKeys.slice();
  if(continued){
   const contract=policy.source_contracts[0];
   ensure(t.entry_kind==="ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"&&t.native_entries_at_preparation===0&&t.original_catalog_sequence===4&&eq(t.source_identity,contract.source)&&eq(plan,contract.current_dependency_plan)&&contract.original_target_index===4&&contract.current_target_index===1&&contract.original_status==="UNENTERED_BLOCKED"&&contract.original_native_entries===0&&contract.original_entry===null&&contract.current_parent_is_continued===false,"Unchanged old4/current1 held source or exact copied Bad parent differs");
   Object.assign(binding,{schema:policy.current_binding_schema,status:"ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT",maximum_total_selected_source_native_entries:1,original_run_authority:{run_id:policy.original_run_id,run_attempt:1,head:policy.original_head,job_id:policy.original_job_id,binding_path:contract.original_global_path,binding_identity:contract.original_binding_identity,binding_commit:contract.original_binding_commit,binding_schema:policy.original_binding_schema,summary_record:contract.original_summary_record,evidence:policy.pins,original_native_entries:0,status:contract.original_status},recursive_continuation:false,original_global_entry_path:contract.original_global_path,continuation_entry_path:path});
   keys=keys.concat(["maximum_total_selected_source_native_entries","original_run_authority","recursive_continuation","original_global_entry_path","continuation_entry_path"]);
  }else{
   ensure(i===1&&t.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION"&&t.native_entries_at_preparation===0&&t.original_catalog_sequence===null,"Only the exact aecf attachment is a fresh original");
  }
  ensure(eq(Object.keys(binding).sort(),keys.sort())&&typeof binding.run_id==="string"&&Number.isInteger(binding.run_attempt),"Binding field-set or scalar types differ");
  const content=JSON.stringify(binding,null,2)+"\n";
  return{target_index:i+1,path,binding,content_utf8:content,content_identity:identityOf(content)};
 });
 let admission=null,raw_admission=null;
 if(input.original_successes!==undefined){
  ensure(input.original_successes.length===2,"Exactly two supported original create-file successes required");
  const entries=input.original_successes.map((s,i)=>{
   const f=files[i],args=s.arguments,res=s.original_response;
   ensure(s.tool==="mcp__codex_apps__github_create_file"&&s.source_git_blob===ordered[i],"Original tool/source order differs");
   ensure(eq(Object.keys(args).sort(),["repository_full_name","branch","path","message","content"].sort())&&args.repository_full_name===m.repository&&args.branch===m.branch&&args.path===f.path&&args.content===f.content_utf8,"Original create_file arguments differ");
   ensure(res.isError===false&&eq(Object.keys(res.structuredContent),["commit_sha"])&&/^[0-9a-f]{40}$/.test(res.structuredContent.commit_sha),"Original supported success response required");
   const commit=s.full_creation_commit,fs=commit.files;
   ensure(commit.sha===res.structuredContent.commit_sha&&commit.parents.length===1&&fs.length===1&&fs[0].filename===f.path&&fs[0].status==="added"&&fs[0].sha===f.content_identity.git_blob,"Exact sole-added creation commit required");
   return{source_git_blob:ordered[i],tool:s.tool,request:{repository_full_name:m.repository,branch:m.branch,path:f.path,content_identity:f.content_identity,sha_argument_supplied:false},response_disposition:"ORIGINAL_SUCCESS_RESULT_COLLECTED",response:{commit_sha:res.structuredContent.commit_sha}};
  });
  admission={schema:"FFBA_ROOT_KEYED_PARENT_TRANSFER_CURRENT24_ADMISSIONS_V1",repository:m.repository,run_id:String(run.id),run_attempt:1,head:run.head_sha,manifest:mid,zero_entry_adoption:policy.pins.adoption,entries};
  ensure(eq(Object.keys(admission).sort(),["schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"].sort())&&typeof admission.run_id==="string"&&Number.isInteger(admission.run_attempt),"Exact current eight-field admission required");
  raw_admission="<!-- FFBA_ROOT_KEYED_PARENT_TRANSFER_CURRENT24_ADMISSIONS_V1 -->\n"+JSON.stringify(admission,null,2)+"\n<!-- /FFBA_ROOT_KEYED_PARENT_TRANSFER_CURRENT24_ADMISSIONS_V1 -->";
 }
 return{files,admission,raw_admission,repository_mutations_performed:0,native_processes_performed:0};
}
