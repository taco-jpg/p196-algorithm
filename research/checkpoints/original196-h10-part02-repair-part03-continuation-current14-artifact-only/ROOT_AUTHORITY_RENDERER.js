// Inert Root-only typed renderer. This file performs no network, source entry, or native action.
function renderH10Current14Authority(input, identityOf){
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
 ensure(Number.isSafeInteger(artifact.id)&&artifact.expired===false&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&artifact.name==="original196-h10-part02-repair-part03-continuation-current14-artifact-only-"+String(run.id)+"-"+suffix,"Exact pre-entry artifact metadata differs");
 }
 ensure(catalog.sources.length===2&&providers.count===14&&providers.accepted_pairs.length===10&&providers.compiled_proof_providers.length===4&&providers.native_inline_providers.length===0&&providers.donors.length===0,"H10 two-subject/fourteen-copy cardinality differs");
 const ordered=["0c6439f9430276197b75b7cc83476517cce30a10","3273045eba04b7ea1e7e235ce3a6557a102c3d0b"];
 ensure(eq(catalog.sources.map(t=>t.source_identity.git_blob),ordered),"Selected source order differs");
 const policy=m.zero_entry_continuation_policy;
 ensure(eq(identityOf(JSON.stringify(policy,null,2)+"\n"),m.zero_entry_continuation_policy_identity),"Exact complete continuation policy bytes differ");
 ensure(eq(m.unentered_original_admissions,[])&&policy.schema==="B537_H10_PART03_ORIGINAL_ZERO_ENTRY_FIRST_CONTINUATION_POLICY_V1"&&m.prior_source_current_disposition==="FRESH_REPAIRED_PART02_AND_ORIGINAL_HELD_PART03_CURRENT14","Only exact held-zero continuation is authorized");
 ensure(policy.original_run_id==="53251953940"&&policy.original_job_id===164911037124&&policy.original_head==="99a2a54baeb27bbf9f7f30f06142b7ec0b9da615"&&eq(policy.original_terminal_statuses,["PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS","COMPILE_OR_INLINE_AUDIT_REJECTED","UNENTERED_BLOCKED"])&&policy.original_admission_accepted===true&&policy.original_admission_failure===null,"Original infrastructure-zero disposition differs");
 ensure(policy.source_contracts.length===1&&eq(policy.source_contracts.map(c=>c.source.git_blob),[ordered[1]])&&eq(policy.current_source_catalog,m.source_catalog)&&eq(policy.current_copy_base,providers.literal_thirteen_provider_basis)&&policy.current_context_count===14&&policy.maximum_continuation_claims_per_source===1&&policy.maximum_total_compiler_entries_per_source===1&&!policy.recursive_continuation&&!policy.old_run_retry&&policy.old_global_file_overwrites===false,"Exact original-source continuation policy differs");
 ensure(String(run.id)!==policy.original_run_id&&run.head_sha!==policy.original_head&&eq(m.source_selection.continued_target_indices,[2])&&eq(m.source_selection.fresh_target_indices,[1]),"Current continuation must be a distinct one-entry run");
 ensure(ordered.every(source=>!m.excluded_prior_source_ids.includes(source)),"The fresh Part02 and held-zero Part03 sources must remain outside consumed exclusions");
 ensure(eq(catalog.audit_vector,[0,0])&&eq(catalog.imported_full_type_vector,[42,60])&&catalog.selected_target_dependencies.length===1&&catalog.selected_target_dependencies[0].consumer_index===2&&catalog.selected_target_dependencies[0].provider_index===1&&catalog.selected_target_dependencies[0].source.git_blob===ordered[0]&&catalog.actual_selected_required_union===14,"Exact copied dependency and audit scope differs");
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
   ensure(t.entry_kind==="ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"&&t.native_entries_at_preparation===0&&t.original_catalog_sequence===null&&eq(t.source_identity,contract.source)&&eq(plan,contract.current_dependency_plan)&&contract.original_target_index===3&&contract.current_target_index===2&&contract.original_status==="UNENTERED_BLOCKED","Unchanged Part03 source or SAME-run repaired-parent plan differs");
   Object.assign(binding,{schema:policy.current_binding_schema,status:"ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT",maximum_total_selected_source_native_entries:1,original_run_authority:{run_id:policy.original_run_id,run_attempt:1,head:policy.original_head,job_id:policy.original_job_id,binding_path:contract.original_global_path,binding_identity:contract.original_binding_identity,binding_commit:contract.original_binding_commit,binding_schema:policy.original_binding_schema,summary_record:contract.original_summary_record,evidence:policy.pins,original_native_entries:0,status:contract.original_status},recursive_continuation:false,original_global_entry_path:contract.original_global_path,continuation_entry_path:path});
   keys=keys.concat(["maximum_total_selected_source_native_entries","original_run_authority","recursive_continuation","original_global_entry_path","continuation_entry_path"]);
  }else{
   const support=providers.compiled_proof_providers[3];
   ensure(t.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION"&&t.native_entries_at_preparation===0&&t.original_catalog_sequence===null&&support.source.git_blob==="039d278a466d6a2187e24bd19e49291d6eb5d022"&&eq(plan,[{kind:"COPIED_EXACT_PROVIDER",module:support.module,source:support.source,object:support.object}]),"Fresh Part02 must use the accepted Part01 copied tuple");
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
  admission={schema:"FFBA_ROOT_H10_PART02_REPAIR_PART03_CURRENT14_ADMISSIONS_V1",repository:m.repository,run_id:String(run.id),run_attempt:1,head:run.head_sha,manifest:mid,zero_entry_adoption:policy.pins.adoption,entries};
  ensure(eq(Object.keys(admission).sort(),["schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"].sort())&&typeof admission.run_id==="string"&&Number.isInteger(admission.run_attempt),"Exact current eight-field admission required");
  raw_admission="<!-- FFBA_ROOT_H10_PART02_REPAIR_PART03_CURRENT14_ADMISSIONS_V1 -->\n"+JSON.stringify(admission,null,2)+"\n<!-- /FFBA_ROOT_H10_PART02_REPAIR_PART03_CURRENT14_ADMISSIONS_V1 -->";
 }
 return{files,admission,raw_admission,repository_mutations_performed:0,native_processes_performed:0};
}
