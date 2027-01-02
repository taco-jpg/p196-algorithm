function checkObservationNineTyped(input,H,render){
 const checks=[],ok=(v,n)=>{checks.push({name:n,passed:!!v});if(!v)throw Error(n);},clone=v=>JSON.parse(JSON.stringify(v));
 const prepared=clone(input.manifest),m=clone(prepared);
 m.status="ROOT_FROZEN_FOR_ONE_EXECUTION";
 m.review_evidence.current_distinct_control_review={status:"SYNTHETIC_FIXTURE_ONLY_NOT_ROOT_APPROVAL"};
 m.review_evidence.Root_freeze_review={status:"SYNTHETIC_FIXTURE_ONLY_NOT_ROOT_APPROVAL"};
 const mt=JSON.stringify(m,null,2)+"\n",mid=H(mt),runId=99000000001,head="1111111111111111111111111111111111111111";
 const run={id:runId,run_attempt:1,status:"in_progress",event:"push",head_branch:"main",head_sha:head,workflow_id:99000001,repository:{full_name:m.repository},path:m.workflow_path};
 const jobs={total_count:1,jobs:[{id:99000002,run_id:runId,status:"in_progress",name:m.workflow_job_name,head_sha:head}]},stem=m.prefix.split("/").pop();
 const artifact=(id,suffix)=>({id,expired:false,workflow_run:{id:runId,head_sha:head},name:stem+"-"+runId+"-"+suffix});
 const x={prepared_manifest:prepared,manifest:m,manifest_utf8:mt,manifest_identity:mid,catalog:input.catalog,catalog_utf8:input.catalog_text,providers:input.providers,provider_catalog_utf8:input.provider_text,run,jobs,probe:artifact(99000003,"audit-probe"),context:artifact(99000004,"initial-context-metadata")};
 const first=render(x,H);
 ok(first.files.length===9&&first.admission===null&&first.repository_mutations_performed===0&&first.native_processes_performed===0,"inert nine-file typed rendering without original successes");
 const successes=first.files.map((f,i)=>({tool:"mcp__codex_apps__github_create_file",source_git_blob:f.binding.source.git_blob,arguments:{repository_full_name:m.repository,branch:"main",path:f.path,message:"SYNTHETIC FIXTURE ONLY "+i,content:f.content_utf8},original_response:{isError:false,structuredContent:{commit_sha:H("SYNTHETIC FIXTURE SUCCESS "+i).git_blob}},full_creation_commit:{sha:H("SYNTHETIC FIXTURE SUCCESS "+i).git_blob,parents:[{sha:head}],files:[{filename:f.path,status:"added",sha:f.content_identity.git_blob}]}}));
 const actualInput={...x,original_successes:successes},out=render(actualInput,H);
 ok(out.files.length===9&&out.admission.entries.length===9&&Object.keys(out.admission).length===7,"nine-success seven-field typed admission");
 for(let i=0;i<9;i++){
  const f=out.files[i],b=f.binding,t=input.catalog.sources[i];
  ok(Object.keys(b).length===31&&b.module===t.module&&b.source.git_blob===t.source_identity.git_blob&&b.global_entry_path===m.global_source_entry_prefix+"/"+t.source_identity.git_blob+".json"&&f.path===b.global_entry_path&&b.max_original_compiler_entries===1&&b.owner_anchor===8302706624,"fresh31 exact selected binding "+i);
  ok(JSON.stringify(JSON.parse(f.content_utf8))===JSON.stringify(b)&&H(f.content_utf8).git_blob===f.content_identity.git_blob&&out.admission.entries[i].request.content_identity.git_blob===f.content_identity.git_blob,"complete typed binding bytes and admission "+i);
  const dep=b.direct_project_dependency_plan;
  ok(dep.length===1&&(i===0?dep[0].kind==="COPIED_EXACT_PROVIDER"&&dep[0].module===input.providers.compiled_proof_providers[4].module:dep[0].kind==="PLANNED_EARLIER_FRESH_TARGET"&&dep[0].target_index===i&&dep[0].source.git_blob===input.catalog.sources[i-1].source_identity.git_blob&&dep[0].required_status==="REQUIRE_FULL_PASS"),"exact copied or same-run parent plan "+i);
 }
 const begin="<!-- "+m.root_binding_details.current_admission_schema+" -->",end="<!-- /"+m.root_binding_details.current_admission_schema+" -->";
 ok(out.raw_admission.split(begin).length===2&&out.raw_admission.split(end).length===2&&JSON.stringify(JSON.parse(out.raw_admission.split(begin)[1].split(end)[0].trim()))===JSON.stringify(out.admission),"unique raw seven-field admission delimiters");
 const fn=input.root_file_creation_authority;
 const capMatch=fn.match(/if len\(ids\) > (\d+) or len\(ids\) != len\(set\(ids\)\)/);
 ok(capMatch&&Number(capMatch[1])===9,"actual assembled Python source admission bound is nine");
 const ids=input.catalog.sources.map(t=>t.source_identity.git_blob);
 function pythonAdmission(a){
  const expected=["schema","repository","run_id","run_attempt","head","manifest","entries"].sort();
  if(!a||typeof a!=="object"||JSON.stringify(Object.keys(a).sort())!==JSON.stringify(expected)||typeof a.run_id!=="string"||!Number.isInteger(a.run_attempt)||!Array.isArray(a.entries))return false;
  if(a.schema!==m.root_binding_details.current_admission_schema||a.repository!==m.repository||a.run_id!==String(runId)||a.run_attempt!==1||a.head!==head||JSON.stringify(a.manifest)!==JSON.stringify(mid))return false;
  const selected=a.entries.map(e=>e.source_git_blob);
  return selected.length<=Number(capMatch[1])&&new Set(selected).size===selected.length&&selected.every(s=>ids.includes(s));
 }
 ok(pythonAdmission(out.admission),"actual Python admission predicate accepts complete nine-entry renderer output");
 const negatives=[];
 function reject(name,mutate){const v=clone(actualInput);mutate(v);let failed=false;try{render(v,H);}catch(e){failed=true;}ok(failed,"typed rejection "+name);negatives.push(name);}
 reject("old live owner",v=>{v.manifest.owner_anchor=8297535583;v.manifest_utf8=JSON.stringify(v.manifest,null,2)+"\n";v.manifest_identity=H(v.manifest_utf8);});
 reject("string numeric run id",v=>v.run.id=String(v.run.id));
 reject("wrong pre-entry artifact namespace",v=>v.probe.name="old-current9-"+runId+"-audit-probe");
 reject("missing supported original success",v=>v.original_successes.pop());
 reject("ten success entries",v=>v.original_successes.push(v.original_successes[0]));
 reject("overwrite SHA supplied",v=>v.original_successes[0].arguments.sha="2222222222222222222222222222222222222222");
 reject("non-sole-added creation",v=>v.original_successes[1].full_creation_commit.files.push(v.original_successes[1].full_creation_commit.files[0]));
 reject("non-freeze manifest mutation",v=>{v.manifest.limits.per_process_seconds++;v.manifest_utf8=JSON.stringify(v.manifest,null,2)+"\n";v.manifest_identity=H(v.manifest_utf8);});
 const admissionMutants=[
  ["numeric admission run",a=>a.run_id=runId],["string admission attempt",a=>a.run_attempt="1"],
  ["extra admission field",a=>a.extra=true],["duplicate source",a=>a.entries[1].source_git_blob=a.entries[0].source_git_blob],
  ["tenth source",a=>a.entries.push({...a.entries[0],source_git_blob:"9999999999999999999999999999999999999999"})],
  ["unselected source",a=>a.entries[0].source_git_blob="9999999999999999999999999999999999999999"],
  ["old head",a=>a.head="2222222222222222222222222222222222222222"],
  ["wrong schema",a=>a.schema="OLD_ADMISSION"]
 ];
 for(const [name,mut]of admissionMutants){const a=clone(out.admission);mut(a);ok(!pythonAdmission(a),"actual Python predicate rejection "+name);negatives.push(name);}
 return{schema:"P196_OBSERVATION_NINE_TYPED_AND_ACTUAL_ADMISSION_PREDICATES_V1",status:"PASS_STATIC_TYPED_FIXTURES",check_count:checks.length,checks,negative_count:negatives.length,negatives,rendered_binding_field_counts:out.files.map(f=>Object.keys(f.binding).length),admission_field_count:Object.keys(out.admission).length,rendered_output_identity:H(JSON.stringify(out,null,2)+"\n"),fixture_only:true,Python_executed:false,claims_created:0,endpoint_calls:0};
}
