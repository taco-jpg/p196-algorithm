// Pure-JS static renderer fixtures; this creates no source authority or network request.
function checkHistoryContinuationTypedAuthority(prepared,catalog,providers,render,identityOf){
 const J=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
 const m=clone(prepared);m.status="ROOT_FROZEN_FOR_ONE_EXECUTION";
 m.review_evidence.current_distinct_control_review={status:"STATIC_FIXTURE_ONLY_NOT_A_REAL_REVIEW"};
 m.review_evidence.Root_freeze_review={status:"STATIC_FIXTURE_ONLY_NOT_A_REAL_FREEZE"};
 const rid=900000000001,head="1".repeat(40),slug=prepared.prefix.split("/").at(-1),textM=J(m);
 const input={prepared_manifest:prepared,manifest:m,manifest_utf8:textM,manifest_identity:identityOf(textM),
 catalog,catalog_utf8:J(catalog),providers,provider_catalog_utf8:J(providers),
 run:{id:rid,run_attempt:1,status:"in_progress",event:"push",head_branch:"main",repository:{full_name:m.repository},path:m.workflow_path,head_sha:head,workflow_id:900000000002},
 jobs:{total_count:1,jobs:[{id:900000000003,run_id:rid,status:"in_progress",name:m.workflow_job_name,head_sha:head,started_at:"2026-12-23T00:00:00Z"}]},
 probe:{id:900000000004,expired:false,workflow_run:{id:rid,head_sha:head},name:slug+"-"+rid+"-audit-probe"},
 context:{id:900000000005,expired:false,workflow_run:{id:rid,head_sha:head},name:slug+"-"+rid+"-initial-context-metadata"}};
 const first=render(input,identityOf);
 const original_successes=first.files.map((f,i)=>{const commit=String(i+2).repeat(40);return{tool:"mcp__codex_apps__github_create_file",source_git_blob:f.binding.source.git_blob,
 arguments:{repository_full_name:m.repository,branch:"main",path:f.path,message:"STATIC FIXTURE ONLY",content:f.content_utf8},
 original_response:{isError:false,structuredContent:{commit_sha:commit}},full_creation_commit:{sha:commit,parents:[{sha:"4".repeat(40)}],files:[{filename:f.path,status:"added",sha:f.content_identity.git_blob}]}};});
 const baseline={...input,original_successes},output=render(baseline,identityOf);
 const fm=x=>{x.manifest_utf8=J(x.manifest);x.manifest_identity=identityOf(x.manifest_utf8);};
 const fc=x=>{x.catalog_utf8=J(x.catalog);x.manifest.source_catalog=identityOf(x.catalog_utf8);x.prepared_manifest.source_catalog=x.manifest.source_catalog;fm(x);};
 const fp=x=>{x.provider_catalog_utf8=J(x.providers);x.manifest.provider_catalog=identityOf(x.provider_catalog_utf8);x.prepared_manifest.provider_catalog=x.manifest.provider_catalog;fm(x);};
 const mutations=[["manifest_raw_changed",x=>x.manifest_utf8+=" "],
["manifest_identity_changed",x=>x.manifest_identity.git_blob="0".repeat(40)],
["manifest_object_changed",x=>x.manifest.status="PREPARED"],
["catalog_raw_changed",x=>x.catalog_utf8+=" "],
["provider_raw_changed",x=>x.provider_catalog_utf8+=" "],
["frozen_status_wrong",x=>{x.manifest.status="ROOT_FROZEN_INACTIVE";fm(x);}],
["extra_freeze_field",x=>{x.manifest.limits.threads=2;fm(x);}],
["run_id_string",x=>x.run.id=String(x.run.id)],
["attempt2",x=>x.run.run_attempt=2],
["completed_run",x=>x.run.status="completed"],
["dispatch_event",x=>x.run.event="workflow_dispatch"],
["wrong_branch",x=>x.run.head_branch="other"],
["wrong_repository",x=>x.run.repository.full_name="other/repo"],
["wrong_workflow",x=>x.run.path+="x"],
["two_jobs_count",x=>x.jobs.total_count=2],
["two_job_rows",x=>x.jobs.jobs.push(clone(x.jobs.jobs[0]))],
["job_id_string",x=>x.jobs.jobs[0].id=String(x.jobs.jobs[0].id)],
["job_run_mismatch",x=>x.jobs.jobs[0].run_id++],
["job_complete",x=>x.jobs.jobs[0].status="completed"],
["job_name",x=>x.jobs.jobs[0].name+="x"],
["job_head",x=>x.jobs.jobs[0].head_sha="0".repeat(40)],
["probe_id_string",x=>x.probe.id=String(x.probe.id)],
["probe_expired",x=>x.probe.expired=true],
["probe_run",x=>x.probe.workflow_run.id++],
["probe_head",x=>x.probe.workflow_run.head_sha="0".repeat(40)],
["probe_name",x=>x.probe.name+="x"],
["context_id_string",x=>x.context.id=String(x.context.id)],
["context_expired",x=>x.context.expired=true],
["context_run",x=>x.context.workflow_run.id++],
["context_head",x=>x.context.workflow_run.head_sha="0".repeat(40)],
["context_name",x=>x.context.name+="x"],
["source_count",x=>{x.catalog.sources.pop();fc(x);}],
["provider_count",x=>{x.providers.count=2;fp(x);}],
["provider_rows",x=>{x.providers.accepted_pairs.pop();fp(x);}],
["compiled_provider_added",x=>{x.providers.compiled_proof_providers.push({});fp(x);}],
["native_provider_added",x=>{x.providers.native_inline_providers.push({});fp(x);}],
["donor_added",x=>{x.providers.donors.push({});fp(x);}],
["source_order",x=>{x.catalog.sources.reverse();fc(x);}],
["future_parent",x=>{x.catalog.sources[0].imports=[x.catalog.sources[1].module];fc(x);}],
["missing_success",x=>x.original_successes.pop()],
["unsupported_tool",x=>x.original_successes[0].tool="other"],
["wrong_success_source",x=>x.original_successes[0].source_git_blob="0".repeat(40)],
["overwrite_sha_argument",x=>x.original_successes[0].arguments.sha="0".repeat(40)],
["wrong_creation_repository",x=>x.original_successes[0].arguments.repository_full_name="other/repo"],
["wrong_creation_branch",x=>x.original_successes[0].arguments.branch="other"],
["wrong_creation_path",x=>x.original_successes[0].arguments.path+="x"],
["wrong_creation_content",x=>x.original_successes[0].arguments.content+=" "],
["error_response",x=>x.original_successes[0].original_response.isError=true],
["invalid_commit_identity",x=>x.original_successes[0].original_response.structuredContent.commit_sha="short"],
["extra_response_field",x=>x.original_successes[0].original_response.structuredContent.extra=true],
["commit_identity_mismatch",x=>x.original_successes[0].full_creation_commit.sha="0".repeat(40)],
["two_parents",x=>x.original_successes[0].full_creation_commit.parents.push({sha:"0".repeat(40)})],
["two_files",x=>x.original_successes[0].full_creation_commit.files.push(clone(x.original_successes[0].full_creation_commit.files[0]))],
["modified_file",x=>x.original_successes[0].full_creation_commit.files[0].status="modified"],
["wrong_file_path",x=>x.original_successes[0].full_creation_commit.files[0].filename+="x"],
["wrong_file_identity",x=>x.original_successes[0].full_creation_commit.files[0].sha="0".repeat(40)]];
 const negative=mutations.map(([name,change])=>{const x=clone(baseline);change(x);let rejected=false,error="";try{render(x,identityOf);}catch(e){rejected=true;error=String(e.message);}if(!rejected)throw Error("Negative accepted "+name);return{name,rejected,error};});

 const policyMutations=[
 ["continued_index_changed",x=>x.manifest.zero_entry_continuation_policy.continued_target_indices=[2]],
 ["fresh_index_changed",x=>x.manifest.zero_entry_continuation_policy.fresh_target_indices=[1]],
 ["recursive_continuation_true",x=>x.manifest.zero_entry_continuation_policy.recursive_continuation=true],
 ["old_run_retry_true",x=>x.manifest.zero_entry_continuation_policy.old_run_retry=true],
 ["old_global_overwrite",x=>x.manifest.zero_entry_continuation_policy.old_global_file_overwrites=1],
 ["second_continuation_allowed",x=>x.manifest.zero_entry_continuation_policy.maximum_continuation_claims_per_source=2],
 ["second_compiler_entry_allowed",x=>x.manifest.zero_entry_continuation_policy.maximum_total_compiler_entries_per_source=2],
 ["old_run_numeric",x=>x.manifest.zero_entry_continuation_policy.original_run_id=Number(x.manifest.zero_entry_continuation_policy.original_run_id)],
 ["wrong_original_schema",x=>x.manifest.zero_entry_continuation_policy.original_binding_schema="OTHER"],
 ["wrong_current_continuation_schema",x=>x.manifest.zero_entry_continuation_policy.current_binding_schema="OTHER"],
 ["wrong_current_admission_schema",x=>x.manifest.zero_entry_continuation_policy.current_admission_schema="OTHER"],
 ["original_entry_nonzero",x=>x.manifest.zero_entry_continuation_policy.source_contracts[0].original_native_entries=1],
 ["original_binding_text_changed",x=>x.manifest.zero_entry_continuation_policy.source_contracts[0].original_binding_full_utf8+=" "],
 ["continuation_uses_original_path",x=>{const q=x.manifest.zero_entry_continuation_policy.source_contracts[0];q.proposed_once_only_continuation_path=q.original_global_path;}],
 ["current_catalog_pin_changed",x=>x.manifest.zero_entry_continuation_policy.current_source_catalog.git_blob="0".repeat(40)],
 ["current_copy_pin_changed",x=>x.manifest.zero_entry_continuation_policy.current_copy_base.git_blob="0".repeat(40)],
 ["continued_parent_as_fresh",x=>x.manifest.zero_entry_continuation_policy.source_contracts[0].current_dependency_plan[0].kind="PLANNED_EARLIER_FRESH_TARGET"],
 ["historical_parent_plan_changed",x=>x.manifest.zero_entry_continuation_policy.source_contracts[0].original_dependency_plan[0].target_index=1]
 ];
 for(const [name,change]of policyMutations){
  const x=clone(baseline);delete x.original_successes;change(x);
  x.prepared_manifest.zero_entry_continuation_policy=clone(x.manifest.zero_entry_continuation_policy);
  x.manifest.unentered_original_admissions=x.manifest.zero_entry_continuation_policy.source_contracts;
  x.prepared_manifest.unentered_original_admissions=clone(x.manifest.unentered_original_admissions);fm(x);
  let rejected=false,error="";try{render(x,identityOf);}catch(e){rejected=true;error=String(e.message);}if(!rejected)throw Error("Negative accepted "+name);negative.push({name,rejected,error});
 }
 const copyMutations=[
 ["proof_provider_missing",x=>x.providers.compiled_proof_providers=[]],
 ["proof_source_changed",x=>x.providers.compiled_proof_providers[0].source.git_blob="0".repeat(40)],
 ["proof_object_changed",x=>x.providers.compiled_proof_providers[0].object.git_blob="0".repeat(40)],
 ["proof_transport_changed",x=>x.providers.compiled_proof_providers[0].transport.kind="BOUNDED_ZLIB_GIT"],
 ["proof_payload_changed",x=>x.providers.compiled_proof_providers[0].transport.payload.git_blob="0".repeat(40)],
 ["proof_policy_changed",x=>x.providers.compiled_proof_providers[0].qualification.policy.git_blob="0".repeat(40)],
 ["catalog_original_full_PASS_authority_changed",x=>x.providers.original_FULL_PASS_authority.git_blob="0".repeat(40)]
 ];
 for(const [name,change]of copyMutations){
  const x=clone(baseline);delete x.original_successes;change(x);
  x.provider_catalog_utf8=J(x.providers);const pin=identityOf(x.provider_catalog_utf8);
  x.manifest.provider_catalog=pin;x.prepared_manifest.provider_catalog=clone(pin);
  x.manifest.zero_entry_continuation_policy.current_copy_base=clone(pin);
  x.prepared_manifest.zero_entry_continuation_policy.current_copy_base=clone(pin);fm(x);
  let rejected=false,error="";try{render(x,identityOf);}catch(e){rejected=true;error=String(e.message);}
  if(!rejected)throw Error("Negative accepted "+name);negative.push({name,rejected,error});
 }
 const fixed={schema:"FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1",fields:8,counts:[36,31]};
 if(JSON.stringify(output.files.map(f=>Object.keys(f.binding).length))!==JSON.stringify(fixed.counts)||Object.keys(output.admission).length!==fixed.fields||output.admission.schema!==fixed.schema)throw Error("Incorrect current typed authority shape");
 if(output.files[0].path===output.files[0].binding.original_global_entry_path||output.files[0].path!==output.files[0].binding.continuation_entry_path)throw Error("Continuation path not distinct");

 return{schema:"ORIGINAL196_HELD_HISTORY_CLOSURE_TYPED_FIXTURES_V1",status:"ALL_STATIC_FIXTURES_PASS",scope:"Pure-JS synthetic inputs only. No actual run, binding, claim, admission or connector call is represented.",
 positive_binding_field_counts:output.files.map(f=>Object.keys(f.binding).length),admission_field_names:Object.keys(output.admission),
 parent_plan_kind:"COPIED_EXACT_PROVIDER",consumer_plan_kind:"PLANNED_EARLIER_FRESH_TARGET",consumer_parent_index:1,
 negative,repository_mutations:0,native_processes:0,connector_create_file_calls:0};
}
