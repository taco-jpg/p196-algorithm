function checkEvenZeroTwoTypedAuthority(I, identityOf) {
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clone=v=>JSON.parse(JSON.stringify(v)),checks=[],negatives=[];
 const ck=(name,test)=>checks.push({name,passed:test===true});
 const render=eval(I.renderer.text+";renderEvenZeroRepairTwoAuthority");
 const prepared=JSON.parse(I.manifest.text),m=clone(prepared),catalog=JSON.parse(I.catalog.text),providers=JSON.parse(I.providers.text);
 m.status="ROOT_FROZEN_FOR_ONE_EXECUTION";
 m.review_evidence.current_distinct_control_review={status:"SYNTHETIC_REVIEW_FIXTURE_NOT_AUTHORITY",identity:identityOf("Synthetic distinct control fixture\n")};
 m.review_evidence.Root_freeze_review={status:"SYNTHETIC_ROOT_FIXTURE_NOT_AUTHORITY",identity:identityOf("Synthetic Root freeze fixture\n")};
 const mt=JSON.stringify(m,null,2)+"\n",mid=identityOf(mt),rid=770000001,jid=880000001,head="0123456789abcdef0123456789abcdef01234567",stem="original196-even-zero-namespace-repair-two-source-current27-artifact-only-";
 const run={id:rid,run_attempt:1,status:"in_progress",event:"push",head_branch:"main",repository:{full_name:"taco-jpg/p196-algorithm"},path:m.workflow_path,head_sha:head,workflow_id:990000001};
 const input={prepared_manifest:prepared,manifest:m,manifest_utf8:mt,manifest_identity:mid,catalog,providers,catalog_utf8:I.catalog.text,provider_catalog_utf8:I.providers.text,run,jobs:{total_count:1,jobs:[{id:jid,run_id:rid,status:"in_progress",name:m.workflow_job_name,head_sha:head}]},probe:{id:660000001,expired:false,name:stem+rid+"-audit-probe",workflow_run:{id:rid,head_sha:head}},context:{id:660000002,expired:false,name:stem+rid+"-initial-context-metadata",workflow_run:{id:rid,head_sha:head}}};
 const first=render(input,identityOf);
 ck("two31-no-success-no-admission",first.files.length===2&&first.files.every(f=>Object.keys(f.binding).length===31)&&first.admission===null&&first.raw_admission===null);
 const all=providers.accepted_pairs.concat(providers.compiled_proof_providers),byModule=new Map(all.map(r=>[r.module,r]));
 first.files.forEach((f,i)=>{
  const t=catalog.sources[i],plan=t.imports.filter(x=>x.startsWith("P196.")).map(module=>{
   if(byModule.has(module)){const p=byModule.get(module);return {kind:"COPIED_EXACT_PROVIDER",module,source:p.source,object:p.object};}
   const j=catalog.sources.findIndex(p=>p.module===module),p=catalog.sources[j];
   if(j<0||j>=i)throw Error("invalid synthetic dependency");
   return {kind:"PLANNED_EARLIER_FRESH_TARGET",module,source:p.source_identity,target_index:j+1,ordered_audits:p.exact_ordered_audit_names,verification_scope:p.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};
  });
  const path=m.global_source_entry_prefix+"/"+t.source_identity.git_blob+".json";
  const expected={schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:m.repository,branch:m.branch,run_id:String(rid),run_attempt:1,head,workflow_id:run.workflow_id,workflow_path:m.workflow_path,job_id:jid,job_name:m.workflow_job_name,owner_anchor:8308936759,claim_marker:m.claim_marker,manifest:mid,controller:m.controller_identity,source_catalog:m.source_catalog,provider_catalog:m.provider_catalog,module:t.module,source:t.source_identity,ordered_audits:t.exact_ordered_audit_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,max_original_compiler_entries:1,probe_artifact:input.probe.id,initial_context_artifact:input.context.id,direct_project_dependency_plan:plan,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",excluded_prior_sources:m.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:path};
  for(const k of Object.keys(expected))ck("binding/"+(i+1)+"/"+k,eq(f.binding[k],expected[k]));
  ck("binding/"+(i+1)+"/byte-identity",eq(identityOf(f.content_utf8),f.content_identity)&&eq(JSON.parse(f.content_utf8),expected)&&f.path===path);
 });
 const successes=first.files.map((f,i)=>{
  const commitSha=(i===0?"a":"b").repeat(40);
  return {tool:"mcp__codex_apps__github_create_file",source_git_blob:catalog.sources[i].source_identity.git_blob,arguments:{repository_full_name:m.repository,branch:"main",path:f.path,message:"SYNTHETIC FIXTURE ONLY",content:f.content_utf8},original_response:{isError:false,structuredContent:{commit_sha:commitSha}},full_creation_commit:{sha:commitSha,parents:[{sha:"c".repeat(40)}],files:[{filename:f.path,status:"added",sha:f.content_identity.git_blob}]}};
 });
 const completed=render({...input,original_successes:successes},identityOf),a=completed.admission;
 ck("admission-seven-fields",eq(Object.keys(a),["schema","repository","run_id","run_attempt","head","manifest","entries"]));
 ck("admission-two-sources",a.entries.length===2&&eq(a.entries.map(e=>e.source_git_blob),catalog.sources.map(t=>t.source_identity.git_blob)));
 ck("admission-exact-types",typeof a.run_id==="string"&&a.run_id===String(rid)&&a.run_attempt===1);
 ck("admission-raw-delimiters",completed.raw_admission.startsWith("<!-- "+a.schema+" -->\n")&&completed.raw_admission.endsWith("\n<!-- /"+a.schema+" -->"));
 ck("zero-actions",completed.repository_mutations_performed===0&&completed.native_processes_performed===0);
 function reject(name,mutate,withSuccess=false){
  const x=clone(input);if(withSuccess)x.original_successes=clone(successes);mutate(x);
  let rejected=false,error="";try{render(x,identityOf);}catch(e){rejected=true;error=e.message;}negatives.push({name,rejected,error});
 }
 const refresh=x=>{x.manifest_utf8=JSON.stringify(x.manifest,null,2)+"\n";x.manifest_identity=identityOf(x.manifest_utf8);};
 reject("unfrozen-status",x=>{x.manifest.status="PREPARED_NOT_FROZEN_NO_EXECUTION";refresh(x);});
 reject("fourth-freeze-field",x=>{x.manifest.maximum_artifacts=17;refresh(x);});
 reject("wrong-live-owner",x=>{x.manifest.owner_anchor=8211901373;x.prepared_manifest.owner_anchor=8211901373;refresh(x);});
 reject("run-id-string",x=>x.run.id=String(rid));
 reject("run-attempt-two",x=>x.run.run_attempt=2);
 reject("workflow-event-dispatch",x=>x.run.event="workflow_dispatch");
 reject("wrong-workflow-path",x=>x.run.path="old.yml");
 reject("two-jobs",x=>{x.jobs.total_count=2;x.jobs.jobs.push(clone(x.jobs.jobs[0]));});
 reject("wrong-job-head",x=>x.jobs.jobs[0].head_sha="f".repeat(40));
 reject("stale-uploader-stem",x=>x.probe.name="original196-old-"+rid+"-audit-probe");
 reject("wrong-context-head",x=>x.context.workflow_run.head_sha="f".repeat(40));
 reject("expired-probe",x=>x.probe.expired=true);
 reject("provider-count28",x=>{x.providers.count=28;x.provider_catalog_utf8=JSON.stringify(x.providers);x.manifest.provider_catalog=identityOf(x.provider_catalog_utf8);x.prepared_manifest.provider_catalog=x.manifest.provider_catalog;refresh(x);});
 reject("catalog-source-order",x=>{x.catalog.sources.reverse();x.catalog_utf8=JSON.stringify(x.catalog);x.manifest.source_catalog=identityOf(x.catalog_utf8);x.prepared_manifest.source_catalog=x.manifest.source_catalog;refresh(x);});
 reject("source-review-change",x=>{x.manifest.review_evidence.source_review.status="UNCLOSED";x.prepared_manifest.review_evidence.source_review.status="UNCLOSED";refresh(x);});
 reject("one-creation",x=>x.original_successes.pop(),true);
 reject("third-creation",x=>x.original_successes.push(clone(x.original_successes[0])),true);
 reject("source-creation-order",x=>x.original_successes.reverse(),true);
 reject("create-sha-overwrite",x=>x.original_successes[0].arguments.sha="d".repeat(40),true);
 reject("wrong-created-content",x=>x.original_successes[0].arguments.content+="\n",true);
 reject("error-success-response",x=>x.original_successes[0].original_response.isError=true,true);
 reject("response-extra-field",x=>x.original_successes[0].original_response.structuredContent.sha="d".repeat(40),true);
 reject("non-sole-added-commit",x=>x.original_successes[0].full_creation_commit.files.push(clone(x.original_successes[0].full_creation_commit.files[0])),true);
 reject("modified-binding-file",x=>x.original_successes[0].full_creation_commit.files[0].status="modified",true);
 reject("wrong-binding-file-hash",x=>x.original_successes[0].full_creation_commit.files[0].sha="f".repeat(40),true);
 reject("merge-creation-commit",x=>x.original_successes[0].full_creation_commit.parents.push({sha:"d".repeat(40)}),true);
 ck("all-targeted-negatives-reject",negatives.every(n=>n.rejected));
 return {schema:"P196_EVEN_ZERO_TWO_CURRENT27_TYPED_AUTHORITY_CHECKS_V1",fixture_kind:"SYNTHETIC_ONLY_NOT_RUN_METADATA_NOT_BINDINGS_NOT_ADMISSION",checks,total:checks.length,passed:checks.filter(x=>x.passed).length,failures:checks.filter(x=>!x.passed),negative_count:negatives.length,negatives,template_shapes:{binding_fields:[31,31],admission_fields:7,source_count:2,copied_count:27,required_count:18,retained_unused:9,parent_edges:[[2,1]]},scope:"The renderer executed only on explicitly synthetic records. No actual create_file, admission, ACTIVATE, Git ref, network run metadata, Python or native execution occurred."};
}