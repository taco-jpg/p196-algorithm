// Inert Root-only typed renderer. This file performs no network, source entry, or native action.
function renderOriginal196PrebadgeGeometryObservationCurrent8Authority(input, identityOf){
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
 ensure(Number.isSafeInteger(artifact.id)&&artifact.expired===false&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&artifact.name==="original196-prebadge-geometry-observation-two-source-current8-environment-repair01-artifact-only-"+String(run.id)+"-"+suffix,"Exact pre-entry artifact metadata differs");
 }
 ensure(catalog.sources.length===2&&providers.count===8&&providers.accepted_pairs.length===6&&providers.compiled_proof_providers.length===2&&providers.native_inline_providers.length===0&&providers.donors.length===0,"Geometry/Observation two-subject/eight-copy cardinality differs");
 const ordered=["4cb534806f1a87b85b8fdaadb65d73cf547875f7","e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71"];
 ensure(eq(catalog.sources.map(t=>t.source_identity.git_blob),ordered),"Selected source order differs");
 const policy=m.zero_entry_continuation_policy;
 ensure(eq(m.unentered_original_admissions,[])&&policy.schema==="P196_PREBADGE_OBSERVATION_SOLE_ZERO_ENTRY_POLICY_V1"&&m.prior_source_current_disposition==="FRESH_GEOMETRY_AND_ORIGINAL_OBSERVATION_ZERO_ENTRY_CONTINUATION_EIGHT_COPIES","Only exact held-zero continuation is authorized");
 ensure(policy.original_run_id==="53246815478"&&policy.original_job_id===164894691723&&policy.original_head==="3fa127e42fb29965f5264de7ce8846713d6770dc"&&eq(policy.original_terminal_statuses,["UNENTERED_BLOCKED"])&&policy.original_admission_accepted===true&&policy.original_admission_failure===null,"Original infrastructure-zero disposition differs");
 ensure(policy.source_contracts.length===1&&eq(policy.source_contracts.map(c=>c.source.git_blob),[ordered[1]])&&eq(policy.current_source_catalog,m.source_catalog)&&eq(policy.current_copy_base,providers.literal_executed_provider_basis)&&policy.current_context_count===8&&policy.maximum_continuation_claims_per_source===1&&policy.maximum_total_compiler_entries_per_source===1&&!policy.recursive_continuation&&!policy.old_run_retry&&policy.old_global_file_overwrites===0,"Exact original-source continuation policy differs");
 ensure(String(run.id)!==policy.original_run_id&&run.head_sha!==policy.original_head&&eq(m.source_selection.continued_target_indices,[2])&&eq(m.source_selection.fresh_target_indices,[1]),"Current continuation must be a distinct one-entry run");
 ensure(ordered.every(source=>!m.excluded_prior_source_ids.includes(source)),"The fresh Geometry and held-zero Observation sources must remain outside consumed exclusions");
 ensure(eq(catalog.audit_vector,[11,9])&&catalog.selected_target_dependencies.length===1&&catalog.selected_target_dependencies[0].consumer_index===2&&catalog.selected_target_dependencies[0].provider_index===1&&catalog.selected_target_dependencies[0].source.git_blob===ordered[0]&&catalog.actual_selected_required_union===8,"Exact copied dependency and audit scope differs");
 const initial=new Map([...providers.accepted_pairs,...providers.compiled_proof_providers].map(p=>[p.module,p])),selected=new Map(catalog.sources.map((t,i)=>[t.module,[i+1,t]]));
 const expectedKeys=["schema","status","repository","branch","run_id","run_attempt","head","workflow_id","workflow_path","job_id","job_name","owner_anchor","claim_marker","manifest","controller","source_catalog","provider_catalog","module","source","ordered_audits","verification_scope","proof_claim","max_original_compiler_entries","probe_artifact","initial_context_artifact","direct_project_dependency_plan","fresh_dependency_policy","excluded_prior_sources","prior_http403_not_resolved_or_retried","root_create_only_file_required","global_entry_path"];
 const files=catalog.sources.map((t,i)=>{
  const plan=t.imports.filter(m=>m.startsWith("P196.")).map(module=>{
   if(initial.has(module)){const p=initial.get(module);return{kind:"COPIED_EXACT_PROVIDER",module,source:p.source,object:p.object};}
   const pair=selected.get(module);ensure(pair&&pair[0]<i+1,"Fresh parent must precede consumer");
   const [target_index,p]=pair;
   return{kind:"PLANNED_EARLIER_FRESH_TARGET",module,source:p.source_identity,target_index,ordered_audits:p.exact_ordered_audit_names,verification_scope:p.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};
  });
  const continued=i===1;
  const path=(continued?m.global_continuation_entry_prefix:m.global_source_entry_prefix)+"/"+t.source_identity.git_blob+".json";
  const binding={schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:m.repository,branch:m.branch,run_id:String(run.id),run_attempt:1,head:run.head_sha,workflow_id:run.workflow_id,workflow_path:m.workflow_path,job_id:job.id,job_name:m.workflow_job_name,owner_anchor:m.owner_anchor,claim_marker:m.claim_marker,manifest:mid,controller:m.controller_identity,source_catalog:m.source_catalog,provider_catalog:m.provider_catalog,module:t.module,source:t.source_identity,ordered_audits:t.exact_ordered_audit_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,max_original_compiler_entries:1,probe_artifact:probe.id,initial_context_artifact:context.id,direct_project_dependency_plan:plan,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",excluded_prior_sources:m.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:path};
  let keys=expectedKeys.slice();
  if(continued){
   const contract=policy.source_contracts[0];
   ensure(t.entry_kind==="ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"&&t.native_entries_at_preparation===0&&t.original_catalog_sequence===3&&eq(t.source_identity,contract.source)&&eq(plan,contract.current_dependency_plan)&&contract.original_target_index===3&&contract.current_target_index===2&&contract.original_status==="UNENTERED_BLOCKED"&&eq(contract.original_blocked_by,["P196.VerticalStack.PrebadgeFixedGeometry"]),"Unchanged Observation source or SAME-run repaired-parent plan differs");
   Object.assign(binding,{schema:policy.current_binding_schema,status:"ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT",maximum_total_selected_source_native_entries:1,original_run_authority:{run_id:policy.original_run_id,run_attempt:1,head:policy.original_head,job_id:policy.original_job_id,binding_path:contract.original_global_path,binding_identity:contract.original_binding_identity,binding_commit:contract.original_binding_commit,binding_schema:policy.original_binding_schema,summary_record:contract.original_summary_record,evidence:policy.pins,original_native_entries:0,status:contract.original_status},recursive_continuation:false,original_global_entry_path:contract.original_global_path,continuation_entry_path:path});
   keys=keys.concat(["maximum_total_selected_source_native_entries","original_run_authority","recursive_continuation","original_global_entry_path","continuation_entry_path"]);
  }else{
   const support=providers.compiled_proof_providers[1];
   ensure(t.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION"&&t.native_entries_at_preparation===0&&t.original_catalog_sequence===null&&support.source.git_blob==="fd1088211e103ef6515b33f4a6dbf776a8517bca"&&eq(plan,[{kind:"COPIED_EXACT_PROVIDER",module:support.module,source:support.source,object:support.object}]),"Fresh Geometry must use the accepted CausalSupport copied tuple");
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
  admission={schema:"FFBA_ROOT_PREBADGE_GEOMETRY_OBSERVATION_CURRENT8_ADMISSIONS_V1",repository:m.repository,run_id:String(run.id),run_attempt:1,head:run.head_sha,manifest:mid,zero_entry_adoption:policy.pins.adoption,entries};
  ensure(eq(Object.keys(admission).sort(),["schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"].sort())&&typeof admission.run_id==="string"&&Number.isInteger(admission.run_attempt),"Exact current eight-field admission required");
  raw_admission="<!-- FFBA_ROOT_PREBADGE_CURRENT8_ENVIRONMENT_REPAIR01_ADMISSIONS_V1 -->\n"+JSON.stringify(admission,null,2)+"\n<!-- /FFBA_ROOT_PREBADGE_CURRENT8_ENVIRONMENT_REPAIR01_ADMISSIONS_V1 -->";
 }
 return{files,admission,raw_admission,repository_mutations_performed:0,native_processes_performed:0};
}
