function equalData(a,b){if(a===b)return true;if(a===null||b===null||typeof a!==typeof b)return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>equalData(v,b[i]));if(typeof a==="object"){const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return equalData(ak,bk)&&ak.every(k=>equalData(a[k],b[k]));}return false;}
async function verifyAdditiveTree(oldSha,newSha,entries,readTree){
 const wanted=new Map(entries.map(e=>[e.path,e]));if(wanted.size!==entries.length)throw Error("duplicate intended path");
 const result={schema:"P196_ADDITIVE_TREE_CHECK_V1",old_tree:oldSha,new_tree:newSha,verified_additions:[],unchanged_siblings:0,tree_pairs:0};
 async function walk(a,b,prefix){
  const old=a?await readTree(a):{tree:[],truncated:false},fresh=await readTree(b);
  if(old.truncated||fresh.truncated)throw Error("truncated tree");result.tree_pairs++;
  const om=new Map(old.tree.map(x=>[x.path,x])),nm=new Map(fresh.tree.map(x=>[x.path,x]));
  const children=new Set([...om.keys(),...nm.keys()]);
  for(const name of children){const path=prefix?prefix+"/"+name:name,ov=om.get(name),nv=nm.get(name),target=wanted.get(path);
   if(target){if(ov||!nv||nv.type!==target.type||nv.mode!==target.mode||nv.sha!==target.sha)throw Error("not exact addition "+path);result.verified_additions.push(path);continue;}
   const contains=entries.some(e=>e.path.startsWith(path+"/"));
   if(contains){if(!nv||nv.type!=="tree"||nv.mode!=="040000"||(ov&&ov.type!=="tree"))throw Error("invalid ancestor "+path);await walk(ov?.sha,nv.sha,path);}
   else {if(!ov||!nv||ov.sha!==nv.sha||ov.type!==nv.type||ov.mode!==nv.mode)throw Error("unexpected mutation "+path);result.unchanged_siblings++;}
  }
 }
 await walk(oldSha,newSha,"");if(result.verified_additions.length!==entries.length)throw Error("missing additions");result.verified_additions.sort();return result;
}
function deriveFresh5Binding(manifest,manifestIdentity,target,providers,metadata){
 const all=[...providers.accepted_pairs,...providers.compiled_proof_providers,...providers.native_inline_providers],byModule=new Map(all.map(p=>[p.module,p]));
 const direct=target.imports.filter(m=>m.startsWith("P196.")).map(module=>{const p=byModule.get(module);if(!p)throw Error("missing copied dependency "+module);return{kind:"COPIED_EXACT_PROVIDER",module,source:p.source,object:p.object};});
 const source=target.source_identity,audits=target.exact_ordered_audit_names;
 return {schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:manifest.repository,branch:manifest.branch,run_id:String(metadata.run_id),run_attempt:1,head:metadata.head,workflow_id:metadata.workflow_id,workflow_path:manifest.workflow_path,job_id:metadata.job_id,job_name:manifest.workflow_job_name,owner_anchor:manifest.owner_anchor,claim_marker:manifest.claim_marker,manifest:manifestIdentity,controller:manifest.controller_identity,source_catalog:manifest.source_catalog,provider_catalog:manifest.provider_catalog,module:target.module,source,ordered_audits:audits,verification_scope:target.verification_scope,proof_claim:target.proof_claim,max_original_compiler_entries:1,probe_artifact:metadata.probe_artifact,initial_context_artifact:metadata.initial_context_artifact,direct_project_dependency_plan:direct,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",excluded_prior_sources:[...manifest.excluded_prior_source_ids],prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:manifest.global_source_entry_prefix+"/"+source.git_blob+".json"};
}
function fillTemplate(value,mapping){if(typeof value==="string"&&Object.prototype.hasOwnProperty.call(mapping,value))return mapping[value];if(Array.isArray(value))return value.map(v=>fillTemplate(v,mapping));if(value&&typeof value==="object")return Object.fromEntries(Object.entries(value).map(([k,v])=>[k,fillTemplate(v,mapping)]));return value;}

function deriveNextFiveBinding(manifest,manifestIdentity,target,providers,catalog,metadata){
 const copied=[...providers.accepted_pairs,...providers.compiled_proof_providers,...providers.native_inline_providers];
 const byModule=new Map(copied.map(p=>[p.module,p]));
 const selected=new Map(catalog.sources.map((p,i)=>[p.module,{target:p,index:i+1}]));
 const current=selected.get(target.module);if(!current)throw Error("target absent");
 const direct=target.imports.filter(m=>m.startsWith("P196.")).map(module=>{
  const s=selected.get(module);
  if(s){if(s.index>=current.index)throw Error("non-earlier selected dependency");return{kind:"PLANNED_EARLIER_FRESH_TARGET",module,target_index:s.index,source:s.target.source_identity,verification_scope:s.target.verification_scope,ordered_audits:s.target.exact_ordered_audit_names,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};}
  const p=byModule.get(module);if(!p)throw Error("missing copied dependency "+module);
  return{kind:"COPIED_EXACT_PROVIDER",module,source:p.source,object:p.object};
 });
 const source=target.source_identity;
 return{schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:manifest.repository,branch:manifest.branch,run_id:String(metadata.run_id),run_attempt:1,head:metadata.head,workflow_id:metadata.workflow_id,workflow_path:manifest.workflow_path,job_id:metadata.job_id,job_name:manifest.workflow_job_name,owner_anchor:manifest.owner_anchor,claim_marker:manifest.claim_marker,manifest:manifestIdentity,controller:manifest.controller_identity,source_catalog:manifest.source_catalog,provider_catalog:manifest.provider_catalog,module:target.module,source,ordered_audits:target.exact_ordered_audit_names,verification_scope:target.verification_scope,proof_claim:target.proof_claim,max_original_compiler_entries:1,probe_artifact:metadata.probe_artifact,initial_context_artifact:metadata.initial_context_artifact,direct_project_dependency_plan:direct,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",excluded_prior_sources:[...manifest.excluded_prior_source_ids],prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:manifest.global_source_entry_prefix+"/"+source.git_blob+".json"};
}

function deriveIsolated12dBinding(manifest,manifestIdentity,target,providers,catalog,policy,metadata){
 const expected=deriveNextFiveBinding(manifest,manifestIdentity,target,providers,catalog,metadata);
 const source=target.source_identity.git_blob;
 const c=policy.source_contracts.find(x=>x.source.git_blob===source);
 if(!c||c.original_native_entries!==0||c.maximum_total_source_native_entries!==1||c.recursive_continuation!==false)throw Error("invalid original zero-entry authority");
 const path=manifest.global_continuation_entry_prefix+"/"+source+".json";
 expected.schema=policy.current_binding_schema;
 expected.status="ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT";
 expected.global_entry_path=path;
 expected.maximum_total_selected_source_native_entries=1;
 expected.original_run_authority={run_id:policy.original_run_id,run_attempt:1,head:policy.original_head,job_id:policy.original_job_id,binding_path:c.original_global_path,binding_identity:c.original_binding_identity,binding_commit:c.original_binding_commit,binding_schema:policy.original_binding_schema,summary_record:c.original_summary_record,evidence:policy.pins,original_native_entries:0,status:"UNENTERED_BLOCKED"};
 expected.recursive_continuation=false;
 expected.original_global_entry_path=c.original_global_path;
 expected.continuation_entry_path=path;
 return expected;
}