function quietRepairOneFixtures(bank,H){
 const t=Object.fromEntries(Object.entries(bank.texts).map(([k,v])=>[k,v.text]));
 const clone=x=>JSON.parse(JSON.stringify(x)),canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const render=Function(t.renderer+";return renderQuietGapRepairOneAuthority;")();
 const p=JSON.parse(t.providers),c=JSON.parse(t.catalog),prepared=JSON.parse(t.manifest),m=clone(prepared),sp=JSON.parse(t.specs)[0],dr=JSON.parse(t.drivers)[c.sources[0].module];
 m.status="ROOT_FROZEN_FOR_ONE_EXECUTION";m.review_evidence.current_distinct_control_review={fixture_only:true};m.review_evidence.Root_freeze_review={fixture_only:true};
 const mt=JSON.stringify(m,null,2)+"\n",mi=H(mt),head="1234567890123456789012345678901234567890",runid=99000330001,jobid=99000330002;
 const run={id:runid,run_attempt:1,status:"in_progress",event:"push",head_branch:"main",head_sha:head,workflow_id:99000330,repository:{full_name:m.repository},path:m.workflow_path};
 const jobs={total_count:1,jobs:[{id:jobid,run_id:runid,status:"in_progress",name:m.workflow_job_name,head_sha:head}]};
 const artifact=(id,suffix)=>({id,expired:false,workflow_run:{id:runid,head_sha:head},name:m.prefix.split("/").pop()+"-"+runid+"-"+suffix});
 const input={prepared_manifest:prepared,manifest:m,manifest_utf8:mt,manifest_identity:mi,catalog:c,catalog_utf8:t.catalog,providers:p,provider_catalog_utf8:t.providers,run,jobs,probe:artifact(99000330003,"audit-probe"),context:artifact(99000330004,"initial-context-metadata")};
 const positive=[],negative=[],ok=(v,n)=>{positive.push({name:n,passed:!!v});if(!v)throw Error(n);};
 const first=render(input,H),target=c.sources[0],file=first.files[0],provider=p.compiled_proof_providers[5];
 ok(first.files.length===1&&first.admission===null&&first.raw_admission===null,"inert one-file result before original create success");
 ok(Object.keys(file.binding).length===31&&file.binding.module===target.module&&eq(file.binding.source,target.source_identity)&&file.binding.owner_anchor===8302706624,"exact31 source/owner fields");
 ok(file.path===m.global_source_entry_prefix+"/"+target.source_identity.git_blob+".json"&&file.binding.global_entry_path===file.path,"unchanged global source-entry path");
 ok(eq(file.binding.direct_project_dependency_plan,[{kind:"COPIED_EXACT_PROVIDER",module:provider.module,source:provider.source,object:provider.object}]),"same exact copied SafeAncestry parent");
 ok(file.binding.run_id===String(runid)&&file.binding.run_attempt===1&&file.binding.head===head&&file.binding.job_id===jobid&&eq(file.binding.manifest,mi),"actual-type run/attempt/head/job/manifest fixture");
 ok(file.binding.max_original_compiler_entries===1&&file.binding.root_create_only_file_required===true&&file.binding.prior_http403_not_resolved_or_retried===true,"once-only original authority flags");
 ok(eq(H(file.content_utf8),file.content_identity)&&eq(JSON.parse(file.content_utf8),file.binding),"complete31-field JSON identity");
 const commit=H("B581 INERT FIXTURE SUCCESS; NO CREATE PERFORMED").git_blob;
 const success={tool:"mcp__codex_apps__github_create_file",source_git_blob:target.source_identity.git_blob,arguments:{repository_full_name:m.repository,branch:m.branch,path:file.path,message:"INERT PEER FIXTURE; NO CREATE PERFORMED",content:file.content_utf8},original_response:{isError:false,structuredContent:{commit_sha:commit}},full_creation_commit:{sha:commit,parents:[{sha:head}],files:[{filename:file.path,status:"added",sha:file.content_identity.git_blob}]}};
 const fullInput={...input,original_successes:[success]},out=render(fullInput,H);
 ok(Object.keys(out.admission).length===7&&out.admission.entries.length===1,"one success and exact seven admission fields");
 const begin=m.root_binding_details.admission_delimiters[0],end=m.root_binding_details.admission_delimiters[1];
 ok(out.raw_admission.split(begin).length===2&&out.raw_admission.split(end).length===2&&eq(JSON.parse(out.raw_admission.split(begin)[1].split(end)[0].trim()),out.admission),"exact single delimiter pair already included");
 ok(out.repository_mutations_performed===0&&out.native_processes_performed===0,"renderer performs no mutation or native action");
 function rejectRender(n,mut){const x=clone(fullInput);mut(x);let failed=false;try{render(x,H);}catch(e){failed=true;}negative.push({name:n,passed:failed,gate:"actual JavaScript renderer"});if(!failed)throw Error(n);}
 const resetManifest=x=>{x.manifest_utf8=JSON.stringify(x.manifest,null,2)+"\n";x.manifest_identity=H(x.manifest_utf8);};
 rejectRender("wrong live owner",x=>{x.manifest.owner_anchor=8211901373;resetManifest(x);});
 rejectRender("changed process cap",x=>{x.manifest.limits.per_process_seconds=1201;resetManifest(x);});
 rejectRender("nonoriginal attempt2",x=>x.run.run_attempt=2);
 rejectRender("wrong workflow",x=>x.run.path+=".old");
 rejectRender("wrong job head",x=>x.jobs.jobs[0].head_sha="0".repeat(40));
 rejectRender("expired pre-entry artifact",x=>x.context.expired=true);
 rejectRender("wrong artifact namespace",x=>x.probe.name="historical-prefix-"+runid+"-audit-probe");
 rejectRender("missing original success",x=>x.original_successes=[]);
 rejectRender("two create successes",x=>x.original_successes.push(clone(x.original_successes[0])));
 rejectRender("overwrite sha supplied",x=>x.original_successes[0].arguments.sha="0".repeat(40));
 rejectRender("mismatched creation content",x=>x.original_successes[0].arguments.content+="\n");
 rejectRender("wrong creation response fields",x=>x.original_successes[0].original_response.structuredContent.other=true);
 rejectRender("modified rather than added file",x=>x.original_successes[0].full_creation_commit.files[0].status="modified");
 rejectRender("creation commit contains second file",x=>x.original_successes[0].full_creation_commit.files.push(clone(x.original_successes[0].full_creation_commit.files[0])));
 const admissionKeys=["schema","repository","run_id","run_attempt","head","manifest","entries"].sort();
 function admission(a){if(!a||!eq(Object.keys(a).sort(),admissionKeys)||typeof a.run_id!=="string"||!Number.isInteger(a.run_attempt)||!Array.isArray(a.entries))return false;if(a.schema!==m.root_binding_details.current_admission_schema||a.repository!==m.repository||a.run_id!==String(runid)||a.run_attempt!==1||a.head!==head||!eq(a.manifest,mi))return false;const ids=a.entries.map(e=>e.source_git_blob);return ids.length<=1&&new Set(ids).size===ids.length&&ids.every(id=>id===target.source_identity.git_blob);}
 ok(admission(out.admission),"direct translation of exact Python one-entry admission accepts renderer");
 for(const[n,mut]of[["numeric run id",a=>a.run_id=runid],["boolean attempt",a=>a.run_attempt=true],["extra top field",a=>a.extra=true],["duplicate source",a=>a.entries.push(clone(a.entries[0]))],["unselected source",a=>a.entries[0].source_git_blob="0".repeat(40)],["wrong manifest",a=>a.manifest.git_blob="0".repeat(40)],["old head",a=>a.head="0".repeat(40)],["old admission schema",a=>a.schema="OLD"]]){const a=clone(out.admission);mut(a);const failed=!admission(a);negative.push({name:n,gate:"exact Python admission predicate translated to JavaScript",passed:failed});if(!failed)throw Error(n);}
 function sourceGate(a){
  const directives=[...a.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(x=>x[1]);
  return eq(a.source_identity,sp.source)&&eq(H(a.full_source_utf8),a.source_identity)&&eq(a.literal_audit_directives,directives)&&directives.length===sp.audits.length
    &&a.expected_audit_count===sp.audits.length&&a.expected_imported_audit_count===sp.imported_audits.length
    &&eq(a.exact_ordered_audit_names,sp.audits)&&eq(a.exact_ordered_imported_audit_names,sp.imported_audits)
    &&eq(a.audit_bindings,dr.bindings)&&a.audit_bindings.every(x=>x.declaration_visibility==="public")
    &&eq(a.imported_type_check_names,[])&&eq(a.imported_api_bindings,[])
    &&a.imported_audit_source_utf8===dr.text&&eq(a.imported_audit_source_identity,dr.identity)
    &&eq(H(a.imported_audit_source_utf8),dr.identity)
    &&eq(a.literal_diagnostic_directives,sp.diagnostic_directives)&&eq(a.ordered_diagnostic_names,sp.diagnostic_names);
 }
 ok(sourceGate(target),"translated full source audit/build gate accepts actual metadata");
 for(const[n,mut]of[["last directive trailing LF",a=>a.literal_audit_directives[4]+="\n"],["source namespace used for imported audits",a=>a.exact_ordered_imported_audit_names=clone(a.exact_ordered_audit_names)],["wrong wrapper qualified binding",a=>a.audit_bindings[0].qualified_name=a.exact_ordered_audit_names[0]],["missing full typed driver theorem",a=>a.imported_audit_source_utf8=a.imported_audit_source_utf8.replace("theorem family_safe_five","theorem changed_safe_five")],["extra diagnostic",a=>a.literal_diagnostic_directives=["#check Nat"]],["changed source identity",a=>a.source_identity.git_blob="0".repeat(40)]]){const a=clone(target);mut(a);const failed=!sourceGate(a);negative.push({name:n,gate:"exact Python source/build predicates translated to JavaScript",passed:failed});if(!failed)throw Error(n);}
 return{schema:"B581_QUIET_GAP_REPAIR_ONE_CURRENT16_TYPED_FIXTURES_V1",status:"PASS_INERT_JS_FIXTURES",positive_count:positive.length,negative_count:negative.length,positive,negative,binding_fields:31,admission_fields:7,rendered_identity:H(JSON.stringify(out,null,2)+"\n"),fixture_authority:false,Python_executed:false,native_processes:0,source_claims:0,ref_changes:0,endpoint_reads:0};
}
