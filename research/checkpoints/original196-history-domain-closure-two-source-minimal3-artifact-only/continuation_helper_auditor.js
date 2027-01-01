(function auditHistoryContinuation(input,hash){
const rows=[],norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
const same=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),check=(label,ok)=>rows.push({label,pass:ok===true}),eq=(label,a,b)=>check(label,same(a,b));
const p=input.policy,v=input.values,old=v.original_source_catalog,original=v.original_manifest,op=v.original_provider_catalog,np=input.providers,cat=input.catalog,S=v.terminal_summary,T=v.terminal_metadata,C=v.original_admission_custody,A=v.adoption,F=v.frame_index,R=v.accepted_parent_receipt;
const run="53149039245",job=164583796173,head="68b70101e1443aa990f4b009931bf92514a16f45",ids=old.sources.map(t=>t.source_identity.git_blob);
for(const[n,id]of Object.entries(p.pins))eq("full original text "+n,hash(input.texts[n]),id);
eq("fourteen inputs",Object.keys(p.pins).length,14);eq("current catalog",hash(input.catalogText),p.current_source_catalog);eq("current providers",hash(input.providerText),p.current_copy_base);
const constants=[...input.helper.matchAll(/r'''([\s\S]*?)'''/g)].map(m=>JSON.parse(m[1]));eq("literal policy",constants[0],p);
eq("current source order",cat.sources.map(t=>t.source_identity.git_blob),[ids[2],"52ceed2ef7176544137f200dccd9fd65c4dbc6e2"]);
for(const[k,e]of Object.entries({original_run_id:run,original_job_id:job,original_head:head,current_context_count:3,current_donor_count:0,current_required_count:3,current_unused_count:0,continued_target_indices:[1],fresh_target_indices:[2],maximum_continuation_claims_per_source:1,maximum_total_compiler_entries_per_source:1,recursive_continuation:false,old_run_retry:false,old_global_file_overwrites:0}))eq("policy "+k,p[k],e);
eq("frozen status",original.status,"ROOT_FROZEN_FOR_ONE_EXECUTION");
for(const[k,n]of [["controller_identity","original_controller"],["source_catalog","original_source_catalog"],["provider_catalog","original_provider_catalog"]])eq("manifest "+k,original[k],p.pins[n]);
eq("old sources",original.source_selection.source_count,3);eq("old providers",original.provider_policy.count,2);
eq("literal legacy rows",np.accepted_pairs,op.accepted_pairs);eq("legacy rows count",np.accepted_pairs.length,2);eq("new copies",np.compiled_proof_providers.length,1);eq("new total",np.count,3);eq("no donors",np.donors,[]);
const parent=np.compiled_proof_providers[0],overlay=p.selected_parent_overlay,oldParent=old.sources[1],c=p.source_contracts[0];
eq("exact new provider",parent,constants[1]);check("prior copy validation",input.copyValidated===true);
eq("provider policy",np.original_FULL_PASS_authority,overlay.proof_provider_policy);
for(const[k,e]of Object.entries({kind:"ACCEPTED_ORIGINAL_FULL_PASS_SAME_MODULE_COPY",original_target_index:2,current_target_index:null,original_source_reentry:false,current_parent_already_passed:true}))eq("overlay "+k,overlay[k],e);
eq("original parent",overlay.original_source,oldParent.source_identity);eq("new source",overlay.selected_source,parent.source);eq("new object",overlay.selected_object,parent.object);eq("parent module",parent.module,oldParent.module);eq("parent imports",parent.imports,oldParent.imports);
for(const[k,x]of [["policy",overlay.proof_provider_policy],["original_receipt",p.pins.accepted_parent_receipt],["Root_adoption",overlay.Root_adoption],["physical_readback",overlay.physical_readback]])eq("copy "+k,parent.qualification[k],x);
eq("receipt source",R.source,parent.source);eq("receipt object",R.object,parent.object);eq("receipt module",R.module,parent.module);
for(const k of ["status","verification_status"])eq("receipt "+k,R[k],"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS");eq("receipt entries",R.invocations,1);
eq("receipt stages",Object.keys(R.stages).sort(),["compile","imported_axiom_audit","official_checker"]);
for(const[n,x]of Object.entries(R.stages)){eq(n+" collected",x.status,"COLLECTED");eq(n+" created",x.process_created,true);eq(n+" exit",x.exit_code,0);eq(n+" timeout",x.wall_timeout,false);}
for(const[k,n]of [["inline_axiom_audit","exact_ordered_audit_names"],["imported_axiom_audit","exact_ordered_imported_audit_names"]]){eq(k+" pass",R[k].passed,true);eq(k+" audits",R[k].expected,oldParent[n]);}
const plan=[{kind:"COPIED_EXACT_PROVIDER",module:parent.module,source:parent.source,object:parent.object}];
eq("copied dependency plan",c.current_dependency_plan,plan);eq("overlay plan",overlay.current_dependency_plan,plan);eq("old index",c.original_target_index,3);eq("current index",c.current_target_index,1);
eq("fresh selected dependency",cat.sources[1].imports,[cat.sources[0].module]);
eq("current selected edge",cat.selected_target_dependencies,[{consumer_index:2,provider_index:1,module:cat.sources[0].module,source:cat.sources[0].source_identity,required_status:"REQUIRE_FULL_PASS"}]);
eq("current catalog count",[cat.source_count,cat.copied_context_count,cat.actual_selected_required_union,cat.retained_unused_providers,cat.total_union_after_all_selected_PASS],[2,3,3,0,5]);
eq("continued entry kind",cat.sources[0].entry_kind,"UNCHANGED_ORIGINAL_ZERO_ENTRY_FIRST_CONTINUATION");
eq("original zero-based index",cat.sources[0].original_zero_entry.source_catalog_index,2);
eq("no reissued original sequence",cat.sources[0].original_catalog_sequence,null);
for(const[n,x]of Object.entries(p.original_entry_invariant_functions)){const f=input.texts.original_controller.slice(x.start_utf8,x.end_utf8);eq("old control "+n,hash(f),x.identity);check("named old control "+n,f.startsWith("def "+n+"("));}
check("ASCII original offsets",input.texts.original_controller.length===hash(input.texts.original_controller).bytes);
eq("sole entry call",input.texts.original_controller.split("        check_target(index, target, lean, checker, env)\n").length-1,1);
const captured=(x)=>JSON.parse(x.structuredContent.content);
for(const k of ["run","jobs","artifacts"]){eq("terminal complete capture "+k,captured(T[k].response),T[k].data);eq("terminal success "+k,T[k].response.isError,false);}
const tr=T.run.data,tj=T.jobs.data,ta=T.artifacts.data;
for(const[k,e]of Object.entries({id:Number(run),run_attempt:1,head_sha:head,head_branch:"main",status:"completed",conclusion:"failure",workflow_id:p.original_workflow_id,path:p.original_workflow_path}))eq("terminal run "+k,tr[k],e);
eq("one original job",tj.jobs.length,1);eq("job id",tj.jobs[0].id,job);eq("job run",tj.jobs[0].run_id,Number(run));eq("job head",tj.jobs[0].head_sha,head);eq("job name",tj.jobs[0].name,p.original_job_name);eq("eight artifacts",ta.total_count,8);
const ci=C.input,rendered=C.rendered,admission=rendered.admission,owner=captured(C.readback.response);
eq("renderer manifest",ci.manifest,original);eq("renderer manifest identity",ci.manifest_identity,p.pins.original_manifest);eq("renderer catalog",ci.catalog,old);eq("renderer providers",ci.providers,op);
for(const[k,n]of [["manifest_utf8","original_manifest"],["catalog_utf8","original_source_catalog"],["provider_catalog_utf8","original_provider_catalog"]])eq("renderer text "+k,hash(ci[k]),p.pins[n]);
eq("renderer run",ci.run.id,Number(run));eq("renderer head",ci.run.head_sha,head);eq("renderer job",ci.jobs.jobs[0].id,job);
eq("renderer mutations",rendered.repository_mutations_performed,0);eq("renderer processes",rendered.native_processes_performed,0);
eq("owner complete capture",owner,C.readback.data);eq("owner id",owner.id,p.original_owner_anchor);eq("owner full body",owner.body,C.arguments.comment);
eq("owner update id",C.original_response.structuredContent,{id:p.original_owner_anchor});eq("owner update success",C.original_response.isError,false);
eq("owner args",Object.keys(C.arguments).sort(),["comment","comment_id","repo_full_name"]);eq("owner repo",C.arguments.repo_full_name,"taco-jpg/p196-algorithm");eq("owner arg id",C.arguments.comment_id,p.original_owner_anchor);
eq("admission exact seven keys",Object.keys(admission).sort(),["entries","head","manifest","repository","run_attempt","run_id","schema"]);
for(const[k,e]of Object.entries({schema:p.original_admission_schema,repository:"taco-jpg/p196-algorithm",run_id:run,run_attempt:1,head,manifest:p.pins.original_manifest}))eq("admission "+k,admission[k],e);
eq("three admission entries",admission.entries.length,3);
const begin=p.original_admission_begin,end=p.original_admission_end,raw=rendered.raw_admission;
check("raw marked admission",raw.startsWith(begin+"\n")&&raw.endsWith("\n"+end)&&raw.split(begin).length===2&&raw.split(end).length===2);
eq("whole admission object",JSON.parse(raw.slice(begin.length,-end.length)),admission);eq("same raw block in owner",owner.body.split(raw).length-1,1);
const creates=[v.original_other_custody,v.original_parent_custody,v.original_child_custody];eq("nested original creations",ci.original_successes,creates);
const initial=Object.fromEntries(op.accepted_pairs.map(v=>[v.module,v])),selected=Object.fromEntries(old.sources.map((v,i)=>[v.module,[i+1,v]])),origins=[];
for(let i=0;i<3;i++){
 const t=old.sources[i],cr=creates[i],args=cr.arguments,bc=JSON.parse(args.content),bid=hash(args.content),cm=captured(cr.full_creation_commit_response),path=p.global_entry_prefix+"/"+t.source_identity.git_blob+".json";
 eq("old source bytes "+i,hash(t.full_source_utf8),t.source_identity);
 eq("create tool "+i,cr.tool,"mcp__codex_apps__github_create_file");eq("create source "+i,cr.source_git_blob,ids[i]);
 eq("create args "+i,Object.keys(args).sort(),["branch","content","message","path","repository_full_name"]);
 eq("create repo "+i,args.repository_full_name,"taco-jpg/p196-algorithm");eq("create branch "+i,args.branch,"main");eq("create path "+i,args.path,path);
 eq("create success "+i,cr.original_response.isError,false);eq("create response keys "+i,Object.keys(cr.original_response.structuredContent),["commit_sha"]);
 eq("complete commit "+i,cm,cr.full_creation_commit);eq("created commit "+i,cm.sha,cr.original_response.structuredContent.commit_sha);
 eq("one parent "+i,cm.parents.length,1);eq("parent "+i,cm.parents[0].sha,p.original_creation_parents[ids[i]]);
 eq("absence "+i,cr.absence_head,cm.parents[0].sha);eq("one file "+i,cm.files.length,1);
 eq("file path "+i,cm.files[0].filename,path);eq("file status "+i,cm.files[0].status,"added");eq("file blob "+i,cm.files[0].sha,bid.git_blob);
 eq("file readback "+i,cr.file_readback.isError,false);eq("full content "+i,cr.file_readback.structuredContent.content,args.content);eq("content blob "+i,cr.file_readback.structuredContent.sha,bid.git_blob);eq("encoding "+i,cr.file_readback.structuredContent.encoding,"utf-8");
 const deps=[];
 for(const m of t.imports.filter(x=>x.startsWith("P196."))){if(initial[m])deps.push({kind:"COPIED_EXACT_PROVIDER",module:m,source:initial[m].source,object:initial[m].object});else{const[j,u]=selected[m];check("earlier dependency "+i,j<i+1);deps.push({kind:"PLANNED_EARLIER_FRESH_TARGET",module:m,source:u.source_identity,target_index:j,ordered_audits:u.exact_ordered_audit_names,verification_scope:u.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"});}}
 const expected={schema:p.original_binding_schema,status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:"taco-jpg/p196-algorithm",branch:"main",run_id:run,run_attempt:1,head,workflow_id:p.original_workflow_id,workflow_path:p.original_workflow_path,job_id:job,job_name:p.original_job_name,owner_anchor:p.original_owner_anchor,claim_marker:p.original_claim_marker,manifest:p.pins.original_manifest,controller:p.pins.original_controller,source_catalog:p.pins.original_source_catalog,provider_catalog:p.pins.original_provider_catalog,module:t.module,source:t.source_identity,ordered_audits:t.exact_ordered_audit_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,max_original_compiler_entries:1,probe_artifact:18405606255,initial_context_artifact:18406075699,direct_project_dependency_plan:deps,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",excluded_prior_sources:original.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:path};
 eq("31 fields "+i,Object.keys(bc).length,31);for(const[k,e]of Object.entries(expected))eq("binding "+i+" "+k,bc[k],e);
 eq("rendered file "+i,rendered.files[i],{target_index:i+1,path,binding:bc,content_utf8:args.content,content_identity:bid});
 const ae={source_git_blob:ids[i],tool:"mcp__codex_apps__github_create_file",request:{repository_full_name:"taco-jpg/p196-algorithm",branch:"main",path,content_identity:bid,sha_argument_supplied:false},response_disposition:"ORIGINAL_SUCCESS_RESULT_COLLECTED",response:cr.original_response.structuredContent};
 eq("original admission entry "+i,admission.entries[i],ae);
 eq("summary binding "+i,S.root_bindings[ids[i]],cm.sha);
 origins.push({source:t.source_identity,module:t.module,path,binding:bc,binding_identity:bid,args,response_capture:cr.original_response,commit:cm,admission_entry:ae});
}
eq("complete original binding inventory",S.root_bindings,Object.fromEntries(origins.map(o=>[o.source.git_blob,o.commit.sha])));

for(const[k,e]of Object.entries({schema:"FFBA_PADDED_ARTIFACT_ONLY_RESULT_V1",run_id:run,head,branch:"main",status:"COMPLETE_WITH_REJECTIONS_OR_UNENTERED",usable_provider_count:2,artifact_count:7,verified_public_theorem_audits:0,accepted_provider_compiles:0,accepted_provider_replays:0,repository_api_mutations:0,repository_checkpoint_operations:0,source_entry_claims_for_blocked_targets:0}))eq("summary "+k,S[k],e);
eq("summary target partition",S.targets.map(r=>r.status),["COMPILE_OR_INLINE_AUDIT_REJECTED","COMPILE_OR_INLINE_AUDIT_REJECTED","UNENTERED_BLOCKED"]);eq("summary entry counts",S.targets.map(r=>r.invocations),[1,1,0]);eq("probe pass",S.audit_probe.status,"PROBE_PASS_NO_P196_CREDIT");eq("probe no project entry",S.audit_probe.project_source_entries,0);
for(const[k,e]of Object.entries({schema:"ROOT361_ORIGINAL_THREE_MINIMAL2_TERMINAL_ADOPTION",repository:"taco-jpg/p196-algorithm",run_id:Number(run),job_id:job,run_attempt:1,head,status:"COMPLETE_TWO_REJECTED_ONE_UNENTERED",original_log_reads:1,accepted_provider_compiles:0,accepted_provider_replays:0,accepted_math_credit:0}))eq("adoption "+k,A[k],e);
for(const[k,e]of Object.entries({raw_original_log:p.original_log,final_summary:p.pins.terminal_summary,terminal_metadata:p.pins.terminal_metadata,frames:p.pins.frame_index,admission_custody:p.pins.original_admission_custody,original_creations:["original_other_custody","original_parent_custody","original_child_custody"].map(n=>p.pins[n])}))eq("adoption identity "+k,A[k],e);
eq("adoption complete three outcomes",A.targets,S.targets.map(r=>Object.fromEntries(["source","module","status","invocations","blocked_by","verification_status"].map(k=>[k,r[k]]))));eq("held adoption outcome",A.targets[2],c.Root_adoption_outcome);
const held=A.unchanged_unentered_source;
for(const[k,e]of Object.entries({source:ids[2],global_binding_held:true,global_creation_commit:c.original_binding_commit,local_entry:null,compiler_invocations:0,sole_continuation_reserved:false}))eq("held adoption "+k,held[k],e);
for(const[k,e]of Object.entries({schema:"ROOT361_ORIGINAL_THREE_NATIVE_FRAMES",run:Number(run),job,raw_log:p.original_log,frame_count:37,unique_count:28}))eq("frames "+k,F[k],e);
eq("all frames",F.frames.length,37);eq("unique saved frame identities",new Set(F.frames.map(x=>x.identity.git_blob)).size,28);
for(const[fidx,f]of F.frames.entries()){eq("frame keys "+fidx,Object.keys(f).sort(),["chunks","identity","label"]);check("frame descriptor "+fidx,typeof f.label==="string"&&Number.isInteger(f.chunks)&&f.chunks>=0&&Number.isInteger(f.identity.bytes)&&f.identity.bytes>=0&&/^[0-9a-f]{64}$/.test(f.identity.sha256)&&/^[0-9a-f]{40}$/.test(f.identity.git_blob));}
eq("only two source-entry frames",F.frames.filter(f=>f.label.startsWith("source-entry/")).map(f=>f.label),ids.slice(0,2).map(s=>"source-entry/"+s+".json"));
eq("final summary saved frame",F.frames.filter(f=>f.label==="cohort/final-summary.json").map(f=>f.identity),[p.pins.terminal_summary]);
for(let i=0;i<2;i++){
 const r=S.targets[i],o=origins[i],entry=r.original_entry;
 eq("entered original source "+i,r.source,o.source);eq("entered original module "+i,r.module,o.module);eq("entered no blockers "+i,r.blocked_by,[]);
 eq("entered rejected verification "+i,r.verification_status,"COMPILE_OR_INLINE_AUDIT_REJECTED");
 for(const[k,e]of Object.entries({commit:o.commit.sha,binding:o.binding,binding_path:o.path,binding_identity:o.binding_identity,created_by_this_controller:false,readback_complete:true,local_status:"EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"}))eq("entered authority "+i+" "+k,entry[k],e);
 const fs=F.frames.filter(f=>f.label==="source-entry/"+ids[i]+".json");eq("entered frame unique "+i,fs.length,1);eq("entry frame exact bytes "+i,hash(JSON.stringify(entry,null,2)+"\n"),fs[0].identity);
 check("consumed old source excluded "+i,cat.excluded_prior_source_ids?.includes(ids[i])||input.excludedSources?.includes(ids[i]));
}
eq("exact eight artifact metadata",ta.artifacts.map(a=>Object.fromEntries(["id","name","size_in_bytes","digest","workflow_run"].map(k=>[k,a[k]]))),constants[2]);
for(const a of ta.artifacts){eq("artifact same run "+a.id,a.workflow_run.id,Number(run));eq("artifact same head "+a.id,a.workflow_run.head_sha,head);eq("artifact branch "+a.id,a.workflow_run.head_branch,"main");}
const carriers=[S.audit_probe.carrier,S.initial_context_carrier,S.final_evidence_carrier];
eq("same three carriers",carriers.map(x=>x.artifact_id),[18405606255,18406075699,18406295414]);
for(const carrier of carriers){
 const found=ta.artifacts.filter(x=>x.id===carrier.artifact_id);eq("carrier unique "+carrier.artifact_id,found.length,1);const a=found[0];
 for(const[k,e]of Object.entries({run,head,immutable_overwrite:false}))eq("carrier "+carrier.artifact_id+" "+k,carrier[k],e);
 eq("carrier exit "+carrier.artifact_id,carrier.transport.exit_code,0);eq("carrier no timeout "+carrier.artifact_id,carrier.transport.wall_timeout,false);
 eq("carrier name "+carrier.artifact_id,a.name,carrier.artifact_name);eq("carrier bytes "+carrier.artifact_id,a.size_in_bytes,carrier.outer_archive.bytes);eq("carrier sha "+carrier.artifact_id,a.digest,"sha256:"+carrier.outer_archive.sha256);
}
eq("admission actual probe",ci.probe,ta.artifacts.find(a=>a.id===18405606255));eq("admission actual context",ci.context,ta.artifacts.find(a=>a.id===18406075699));

const row=S.targets[2],o=origins[2],target=cat.sources[0],oldTarget=old.sources[2];
eq("held exact summary row",row,c.original_summary_row);eq("held null entry",row.original_entry,null);eq("held null verification",row.verification_status,null);
check("held no object or stages",["stages","object","object_versions","compile_carrier","final_carrier"].every(k=>!(k in row)));
eq("held single original blocker",row.blocked_by,[oldParent.module]);eq("held source",row.source,c.source);eq("held module",row.module,c.module);
eq("current held source",target.source_identity,c.source);eq("current literal full Lean",target.full_source_utf8,oldTarget.full_source_utf8);eq("current imports",target.imports,c.imports);eq("old exact imports",oldTarget.imports,c.imports);
eq("current inline audits",target.exact_ordered_audit_names,c.ordered_audits);eq("original inline audits",oldTarget.exact_ordered_audit_names,c.ordered_audits);eq("imported audit list",target.exact_ordered_imported_audit_names,oldTarget.exact_ordered_imported_audit_names);
eq("verification scope",target.verification_scope,c.verification_scope);eq("proof claim",target.proof_claim,c.proof_claim);eq("current source hash",hash(target.full_source_utf8),c.source);
eq("original audit count",row.expected_public_theorem_audits,target.exact_ordered_audit_names.length);eq("original imported report count",row.expected_imported_axiom_reports,target.exact_ordered_imported_audit_names.length);
eq("original source entry count",c.original_native_entries,0);eq("maximum total entries",c.maximum_total_source_native_entries,1);eq("no recursive continuation",c.recursive_continuation,false);
eq("held global path",c.original_global_path,p.global_entry_prefix+"/"+ids[2]+".json");eq("held continuation path",c.proposed_once_only_continuation_path,p.continuation_entry_prefix+"/"+ids[2]+".json");
eq("summary provenance",c.original_summary_record,{container:p.pins.terminal_summary,json_pointer:"/targets/2",kind:"EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"});
eq("held binding identity",o.binding_identity,c.original_binding_identity);eq("held binding pin",o.binding_identity,p.pins.original_binding);eq("held exact source-binding bytes",o.args.content,input.texts.original_binding);eq("held contract full bytes",o.args.content,c.original_binding_full_utf8);
eq("held saved binding object",o.binding,v.original_binding);eq("held binding commit",o.commit.sha,c.original_binding_commit);eq("held binding parent",o.commit.parents[0].sha,c.original_binding_parent);eq("held original plan",o.binding.direct_project_dependency_plan,c.original_dependency_plan);eq("held admission entry",o.admission_entry,c.original_admission_entry);
const oldPlan=c.original_dependency_plan;eq("old parent plan count",oldPlan.length,1);
for(const[k,e]of Object.entries({kind:"PLANNED_EARLIER_FRESH_TARGET",module:parent.module,target_index:2,source:overlay.original_source,ordered_audits:oldParent.exact_ordered_audit_names,verification_scope:oldParent.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}))eq("old planned parent "+k,oldPlan[0][k],e);
const cm=o.commit,file=cm.files[0],authority={
 schema:"FFBA_PRESERVED_ACTUAL17_BLOCKED_ZERO_ENTRY_AUTHORITY_V1",source:c.source,module:c.module,ordered_audits:target.exact_ordered_audit_names,
 original_run_id:run,original_job_id:job,original_head:head,original_binding_path:c.original_global_path,original_binding_identity:c.original_binding_identity,original_binding_commit:c.original_binding_commit,original_binding:o.binding,
 original_create_file_arguments:o.args,original_create_file_response:o.response_capture,
 original_single_added_file_commit:{sha:cm.sha,parents:cm.parents.map(x=>x.sha),file:{filename:file.filename,status:file.status,sha:file.sha}},
 original_commit_verification_provenance:{kind:"ORIGINAL_COMPLETE_CREATE_FILE_COMMIT_CAPTURE",container:p.pins.original_child_custody,original_create_file_success_container:p.pins.original_child_custody},
 original_owner_admission:admission,original_summary_record:c.original_summary_record,original_summary_row:row,original_native_entries:0,zero_entry_evidence:p.pins,
 zero_entry_control_flow:"EXACT_PINNED_BLOCKER_BRANCH_SKIPS_SOLE_CHECK_TARGET_CALL_AND_NEVER_OVERWRITES_ENTERED_OUTCOMES",
 original_binding_run_id_preserved_as_string:true,original_failure_status_preserved:true,current_dependency_plan:plan,recursive_continuation:false
};

eq("established authority fields",Object.keys(authority).length,25);eq("authority source index",authority.source.git_blob,ids[2]);eq("authority current copied plan",authority.current_dependency_plan,plan);
eq("three exact embedded constants",constants.length,3);
check("requires prior validated copied provider",input.helper.includes('require(MOD11_COPY_VALIDATED is True,'));
check("original global file not rewritten",!/\b(?:create_file|update_ref|create_ref|delete_ref|Popen|exec_command)\s*\(/.test(input.helper));
check("no original log endpoint or object payload request",!input.helper.includes('blob(policy["original_log"]')&&!input.helper.includes('blob(parent["object"]')&&!input.helper.includes('/logs'));
check("no early parent resolver call",!input.helper.includes("resolved = resolve_direct_dependencies("));
check("blocks consumed old source hashes",input.helper.includes('source_ids[offset] in EXCLUDED_PRIOR_SOURCES'));
check("only validator declaration",input.helper.split(/^def /m).length-1===1);
check("preserved25 field tail",input.helper.slice(input.helper.indexOf('    commit, files = origin["commit"]'))===input.priorHelper.slice(input.priorHelper.indexOf('    commit, files = origin["commit"]')));
check("current continuation destination explicit",input.helper.includes('policy["continued_target_indices"] == [1]')&&input.helper.includes('policy["fresh_target_indices"] == [2]'));
check("current catalog pinned",input.helper.includes(p.current_source_catalog.git_blob));check("current provider catalog pinned",input.helper.includes(p.current_copy_base.git_blob));
return {schema:"HISTORY9A_HELPER_STATIC_DATA_AUDIT_V1",mode:"PURE_JS_STATIC_AND_HELD_JSON_ONLY_NO_PYTHON_OR_NATIVE_EXECUTION",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),rows,
 authority,authority_keys:Object.keys(authority),original_bindings:origins.map(x=>({identity:x.binding_identity,commit:x.commit.sha})),
 integration:{copied_parent_validator_flag:"MOD11_COPY_VALIDATED",copied_parent_policy:overlay.proof_provider_policy,required_excluded_sources:ids.slice(0,2),continued:[1],fresh:[2],selected_edge:[2,1],returned_fields:25,
 qualification:"Only the complete helper text and held evidence are checked here; the assembled controller, frozen manifest, other four process helpers, native entry and copy-provider validator remain outside this helper-authoring result."}};
})