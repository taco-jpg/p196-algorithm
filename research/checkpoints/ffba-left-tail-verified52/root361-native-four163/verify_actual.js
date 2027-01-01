function reviewOriginalCurrent17(d,identity){
 const checks=[],ck=(label,p)=>{checks.push({label,passed:!!p});if(!p)throw Error(label);};
 const normalize=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(normalize):Object.fromEntries(Object.keys(x).sort().map(k=>[k,normalize(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(normalize(a))===JSON.stringify(normalize(b));
 const PASS="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",allowed=["propext","Classical.choice","Quot.sound"],accepted=[],rejected=[],unentered=[];
 ck("terminal original run",d.run.id===53201141309&&d.run.run_attempt===1&&d.run.status==="completed"&&d.run.head_sha===d.head&&d.run.event==="push"&&d.run.head_branch==="main");
 ck("terminal original job",d.job.id===164748337072&&d.job.run_id===d.run.id&&d.job.status==="completed"&&d.job.head_sha===d.head);
 ck("exact frozen manifest",eq(identity(d.manifest.raw),d.manifest.identity)&&d.manifest.data.status==="ROOT_FROZEN_FOR_ONE_EXECUTION");
 ck("four actual subjects",d.receipts.length===4&&d.catalog.sources.length===4);
 for(let i=0;i<4;i++){
  const r=d.receipts[i],s=d.catalog.sources[i],c=d.creations[i],n="target"+(i+1);
  ck(n+" exact subject",r.module===s.module&&eq(r.source,s.source_identity)&&eq(r.source_catalog,d.manifest.data.source_catalog)&&r.source_catalog_index===i);
  ck(n+" actual head/manifest",r.source_commit===d.head&&eq(r.input_manifest,d.manifest.identity));
  ck(n+" no accepted replay",r.accepted_provider_compiles===0&&r.accepted_provider_replays===0);
  if(r.status.startsWith("UNENTERED")){ck(n+" zero entries",r.invocations===0&&r.original_entry===null);unentered.push({target:i+1,source:r.source,status:r.status,invocations:r.invocations});continue;}
  ck(n+" unchanged full source",r.exact_source_utf8===s.full_source_utf8&&eq(identity(r.exact_source_utf8),s.source_identity)&&eq(r.source_after,s.source_identity)&&eq(r.imports,s.imports));
  ck(n+" sole native entry",r.invocations===1&&r.local_exclusive_intent_created===true&&r.source_entry_claim_created===true&&r.source_entry_claim_created_by_runner===false);
  ck(n+" actual create-only binding",r.original_entry.commit===c.original_response.structuredContent.commit_sha&&eq(r.original_entry.binding,c.binding)&&eq(r.original_entry.binding_identity,c.binding_identity));
  if(i>=2)ck(n+" retained original zero-entry authority",r.original_run_source_native_entries===0&&r.original_run_id==="53192185183"&&r.maximum_total_selected_source_native_entries===1&&r.recursive_continuation===false&&eq(r.original_zero_entry_adoption,d.manifest.data.zero_entry_continuation_policy.pins.adoption));
  for(const [stage,t]of Object.entries(r.stages))for(const stream of["stdout","stderr"])ck(n+" "+stage+" "+stream,eq(identity(t[stream]),t[stream+"_identity"]));
  if(r.status!==PASS){rejected.push({target:i+1,source:r.source,status:r.status,verification_status:r.verification_status,invocations:r.invocations});continue;}
  ck(n+" FULL PASS",r.verification_status===PASS&&r.transport_status==="ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED");
  ck(n+" three stages",eq(Object.keys(r.stages).sort(),["compile","imported_axiom_audit","official_checker"]));
  for(const [stage,t]of Object.entries(r.stages))ck(n+" "+stage+" collected success",t.status==="COLLECTED"&&t.process_created===true&&t.exit_code===0&&t.wall_timeout===false);
  ck(n+" official same module",r.stages.official_checker.stdout==="replaying "+r.module+"\n");
  for(const [key,names]of[["inline_axiom_audit",s.exact_ordered_audit_names],["imported_axiom_audit",s.exact_ordered_imported_audit_names]]){
   const a=r[key];ck(n+" "+key,a.passed===true&&eq(a.expected,names)&&eq(a.reports.map(x=>x.name),names)&&a.reports.every(x=>x.axioms.every(v=>allowed.includes(v))));
  }
  ck(n+" imported complete audit",r.imported_audit_source_utf8===s.imported_audit_source_utf8&&eq(identity(r.imported_audit_source_utf8),s.imported_audit_source_identity)&&r.imported_api_type_checks.passed===true);
  ck(n+" runtime intact",r.runtime_integrity_before.status==="EXACT"&&r.runtime_integrity_before.standard_object_count===1471&&eq(r.runtime_integrity_before,r.runtime_integrity_after));
  ck(n+" providers intact",r.provider_source_objects_unchanged===true&&r.compile_preserved_before_checker===true);
  ck(n+" unchanged unique object captured across all stages",r.object_versions.length===1&&r.object_versions[0].stage==="compile"&&r.object_versions.every(v=>eq(v.identity,r.object)));
  for(const key of["compile_carrier","final_carrier"]){
   const p=r[key],a=d.artifacts.find(a=>a.id===p.artifact_id);
   ck(n+" "+key+" immutable",p.run===String(d.run.id)&&p.head===d.head&&p.immutable_overwrite===false&&p.transport.exit_code===0&&p.transport.wall_timeout===false);
   ck(n+" "+key+" metadata",!!a&&a.expired===false&&a.name===p.artifact_name&&a.workflow_run.id===d.run.id&&a.workflow_run.head_sha===d.head&&a.size_in_bytes===p.outer_archive.bytes&&a.digest==="sha256:"+p.outer_archive.sha256);
  }
  for(const e of r.original_entry.resolved_project_providers_before_entry){
   if(e.kind==="COPIED_EXACT_PROVIDER"){
    const p=[...d.providers.accepted_pairs,...d.providers.compiled_proof_providers].find(p=>p.module===e.module);
    ck(n+" copied "+e.module,!!p&&eq(p.source,e.source)&&eq(p.object,e.object)&&e.resolution==="EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED");
   }else{
    const p=d.receipts[e.target_index-1];
    ck(n+" same-run "+e.module,e.target_index<=i&&p.status===PASS&&p.verification_status===PASS&&p.module===e.module&&eq(p.source,e.source)&&eq(p.object,e.object)&&p.original_entry.commit===e.original_binding_commit&&e.resolution==="SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED");
   }
  }
  accepted.push({target:i+1,module:r.module,source:r.source,object:r.object,audits:s.exact_ordered_audit_names,status:PASS,compile_carrier:r.compile_carrier,final_carrier:r.final_carrier});
 }
 return{checks,accepted,rejected,unentered};
}
