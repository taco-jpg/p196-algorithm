function verifyPaddingTwo28Joins(I,H){
 const {accepted:a,rejected:b,accepted_identity:aid,summary:s,artifacts,bindings,successes,admission,frames,catalog,manifest}=I;
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const rows=[],ck=(name,pass)=>{rows.push({name,pass:!!pass});if(!pass)throw Error(name);};
 ck("two exact original result rows",s.run_id==="53351261759"&&s.head==="e1287aab1f19c5c050873ff6d50460eea8df2854"&&s.targets.length===2);
 ck("accepted supplier exact source/object",a.source.git_blob==="11f6fbdeec44c08355439b76902144ae1b8926fa"&&a.object.git_blob==="1ee6539cb169c73363e9c41b6b92b25b7d682e13"&&a.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS");
 for(const[r,i]of[[a,0],[b,1]]){
  ck("source"+i+" exact full text",eq(H(r.exact_source_utf8),catalog.sources[i].source_identity)&&eq(r.source_after,r.source)&&eq(r.source,catalog.sources[i].source_identity));
  ck("source"+i+" original binding",eq(r.original_entry.binding,bindings.files[i].binding)&&eq(r.original_entry.binding_identity,bindings.files[i].content_identity)&&r.original_entry.commit===successes[i].original_response.structuredContent.commit_sha&&r.original_entry.readback_complete===true);
  ck("source"+i+" exact admission",eq(r.original_entry.creation_authority.original_connector_record,admission.entries[i])&&r.original_entry.creation_authority.single_added_file_commit_verified===true);
  for(const name of["compile_carrier","final_carrier"]){const c=r[name],m=artifacts.artifacts.find(x=>x.id===c.artifact_id);ck("source"+i+" "+name+" actual immutable metadata",m&&m.expired===false&&m.name===c.artifact_name&&m.size_in_bytes===c.outer_archive.bytes&&m.digest==="sha256:"+c.outer_archive.sha256&&m.workflow_run.id===53351261759&&m.workflow_run.head_sha===s.head);}
  ck("source"+i+" no provider rebuild or replay",r.accepted_provider_compiles===0&&r.accepted_provider_replays===0&&r.provider_source_objects_unchanged===true);
  ck("source"+i+" literal runtime",eq(r.runtime_integrity_before,r.runtime_integrity_after)&&r.runtime_integrity_before.lean_sha256===manifest.runtime.lean_binary_sha256);
 }
 const deps=b.original_entry.resolved_project_providers_before_entry;
 ck("exact same-run supplier count",deps.length===1);
 const p=deps[0];
 ck("same-run supplier source/object/receipt",eq(p.source,a.source)&&eq(p.object,a.object)&&eq(p.final_local_receipt,aid)&&p.original_binding_commit===a.original_entry.commit);
 ck("same-run supplier original artifact pair",eq(p.compile_carrier,a.compile_carrier)&&eq(p.final_carrier,a.final_carrier)&&p.resolution==="SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED");
 ck("Padding original compile-only failure",b.status==="COMPILE_OR_INLINE_AUDIT_REJECTED"&&b.verification_status===b.status&&b.invocations===1&&Object.keys(b.stages).length===1&&b.stages.compile.exit_code===1&&b.stages.compile.wall_timeout===false&&!b.object&&!b.imported_axiom_audit&&!b.imported_api_type_checks);
 const c=b.stages.compile;
 ck("complete measured Padding diagnostics",c.stdout===frames["target002-complete/target002-compile.stdout.txt"].raw&&eq(H(c.stdout),c.stdout_identity)&&c.stdout.includes("unknown identifier 'u.low'")&&c.stdout.includes("unknown identifier 'u'"));
 ck("failed source remains held",b.original_entry.once_only_claim_remains_held_on_any_failure===true&&s.targets[1].status===b.status&&s.targets[1].invocations===1);
 ck("summary no accepted replay",s.accepted_provider_compiles===0&&s.accepted_provider_replays===0&&s.repository_api_mutations===0);
 return{schema:"P196_ROOT361_PADDING_TWO28_ORIGINAL_JOIN_CHECKS_V1",rows,total:rows.length,failed:0};
}
