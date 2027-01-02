function checkHistoricalMod11Owner(V,P,C,M,H){
 const out=[],canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),need=(ok,label)=>{out.push({label,passed:!!ok});if(!ok)throw Object.assign(Error(label),{results:out});};
 const val=r=>{need(r&&r.isError!==true&&r.structuredContent&&typeof r.structuredContent==="object","supported original response");return typeof r.structuredContent.content==="string"?JSON.parse(r.structuredContent.content):r.structuredContent;};
 const old=V.original_manifest,creation=V.original_creation_custody,adm=V.original_admission_custody,b=JSON.parse(creation.arguments.content),a=adm.actual_input,run=a.run,job=a.jobs.jobs[0],s=V.terminal_summary;
 const provider=C.MOD11_PROVIDER_SPEC,dep=C.MOD11_ORIGINAL_PROVIDER_SPECS[1];
 const expected={schema:P.original_binding_schema,status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:"taco-jpg/p196-algorithm",branch:"main",run_id:P.original_run_id,run_attempt:1,head:P.original_head,workflow_id:run.workflow_id,workflow_path:run.path,job_id:P.original_job_id,job_name:job.name,owner_anchor:old.owner_anchor,claim_marker:old.claim_marker,manifest:P.pins.original_manifest,controller:P.pins.original_controller,source_catalog:P.pins.original_source_catalog,provider_catalog:P.pins.original_provider_catalog,module:provider.module,source:provider.source,ordered_audits:P.ordered_audits,verification_scope:P.verification_scope,proof_claim:P.proof_claim,max_original_compiler_entries:1,probe_artifact:s.audit_probe.carrier.artifact_id,initial_context_artifact:s.initial_context_carrier.artifact_id,direct_project_dependency_plan:[{kind:"COPIED_EXACT_PROVIDER",module:dep.module,source:dep.source,object:dep.object}],fresh_dependency_policy:old.fresh_dependency_policy,excluded_prior_sources:old.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:creation.arguments.path};
 need(Object.keys(b).length===31&&Object.keys(expected).length===31,"actual original31-field cardinality");
 for(const k of Object.keys(expected))need(same(b[k],expected[k]),"original31 "+k);
 need(same(H(creation.arguments.content),V.original_receipt.original_entry.binding_identity),"literal original binding bytes");
 need(same(val(creation.file_readback),b)&&same(V.original_receipt.original_entry.binding,b),"complete original binding readbacks");
 need(old.owner_anchor===8211901373,"historical owner exact8211901373");
 need(M.owner_anchor===8297535583,"current owner exact8297535583");
 need(adm.arguments.comment_id===old.owner_anchor,"original admission argument owner");
 need(val(adm.original_response).id===old.owner_anchor,"original admission response owner");
 need(val(adm.readback).id===old.owner_anchor,"original full owner readback");
 const expectedKeys=["schema","repository","run_id","run_attempt","head","manifest","entries"].sort(),block=adm.rendered.admission;
 need(same(Object.keys(block).sort(),expectedKeys)&&typeof block.run_id==="string"&&Number.isInteger(block.run_attempt),"complete original seven-field admission");
 need(block.schema===P.original_admission_schema&&block.run_id===P.original_run_id&&block.head===P.original_head&&same(block.manifest,P.pins.original_manifest),"original admission exact run/manifest");
 need(adm.rendered.raw_admission.startsWith(P.original_admission_begin+"\n")&&adm.rendered.raw_admission.endsWith("\n"+P.original_admission_end),"original delimiters retained");
 const raw=adm.rendered.raw_admission.split(P.original_admission_begin)[1].split(P.original_admission_end)[0].trim();
 need(same(JSON.parse(raw),block),"original raw JSON admission");
 need(block.entries.some(e=>e.source_git_blob===provider.source.git_blob&&e.request.path===creation.arguments.path&&same(e.request.content_identity,H(creation.arguments.content))),"original source entry identity in admission");
 return {schema:"HISTORY_PAIR_ACTUAL_MOD11_OWNER_REGRESSION_V1",count:out.length,all_passed:true,results:out,python_executed:false};
}