function buildFamilyRepairHistory(B,H) {
 const J=k=>JSON.parse(B[k].text),a=J("original_authority"),s=J("original_summary"),m=J("basis_manifest"),c=J("basis_catalog");
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(x,y)=>JSON.stringify(canon(x))===JSON.stringify(canon(y));
 const checks=[],ck=(label,x,y=true)=>{const pass=eq(x,y);checks.push({label,pass});if(!pass)throw Error(label);};
 const rendered=Function(B.basis_renderer.text+";return renderFamilyFourAuthority;")()(a.input,H);
 ck("complete original renderer response",rendered,a.result);
 ck("original saved admission retains one final LF",a.result.raw_admission+"\n",B.original_admission.text);
 ck("actual original run/job/head",[a.run,a.job,a.head],[53314759177,165109694491,"72f0e1652fc1f99e9a731142993d670fbef2e117"]);
 ck("original frozen manifest",a.manifest,B.basis_manifest.identity);
 ck("original copied context remains SAME30",H(a.input.provider_catalog_utf8),B.basis_providers.identity);
 ck("terminal outcome vector",s.targets.map(t=>[t.status,t.invocations]),[["PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",1],["COMPILE_OR_INLINE_AUDIT_REJECTED",1],["COMPILE_OR_INLINE_AUDIT_REJECTED",1],["UNENTERED_BLOCKED",0]]);
 const measured=[];
 for(const [role,index]of [["inverse",1],["second",2]]){
  const rr=B[role+"_failure"],r=JSON.parse(rr.text),f=a.result.files[index],q=a.input.original_successes[index],entry=r.original_entry;
  ck(role+" exact old source",r.source,c.sources[index].source_identity);
  ck(role+" original source full text",H(r.exact_source_utf8),r.source);
  ck(role+" original receipt terminal row",{source:r.source,status:r.status,invocations:r.invocations,original_entry:r.original_entry},{source:s.targets[index].source,status:s.targets[index].status,invocations:s.targets[index].invocations,original_entry:s.targets[index].original_entry});
  ck(role+" original binding31",Object.keys(entry.binding).length,31);
  ck(role+" original complete binding",entry.binding,f.binding);
  ck(role+" original exact binding bytes",H(f.content_utf8),entry.binding_identity);
  ck(role+" create-only original source path",entry.binding_path,m.global_source_entry_prefix+"/"+r.source.git_blob+".json");
  ck(role+" original successful sole-create",entry.commit,q.original_response.structuredContent.commit_sha);
  ck(role+" exact authority tuple",[entry.binding.run_id,entry.binding.job_id,entry.binding.head,entry.binding.owner_anchor,entry.binding.manifest],[String(a.run),a.job,a.head,m.owner_anchor,B.basis_manifest.identity]);
  ck(role+" original compiler invocation",r.invocations,1);
  ck(role+" no later native stage",Object.keys(r.stages),["compile"]);
  ck(role+" measured compiler exit",[r.stages.compile.status,r.stages.compile.process_created,r.stages.compile.exit_code,r.stages.compile.wall_timeout],["COLLECTED",true,1,false]);
  ck(role+" saved original stdout",H(r.stages.compile.stdout),r.stages.compile.stdout_identity);
  ck(role+" saved original stderr",H(r.stages.compile.stderr),r.stages.compile.stderr_identity);
  ck(role+" exact manifest/catalog/commit",[r.input_manifest,r.source_catalog,r.source_commit],[B.basis_manifest.identity,B.basis_catalog.identity,a.head]);
  ck(role+" no accepted provider compile/replay",[r.accepted_provider_compiles,r.accepted_provider_replays],[0,0]);
  const d=J(role+"_delta"),fresh=B[role+"_source"];
  ck(role+" fresh repair source",d.after,fresh.identity);
  ck(role+" consumed source in exact delta",d.before,r.source);
  const spans=d.spans.map(x=>({offset:x.old_start_utf16??x.start,before:x.before,after:x.after})).sort((x,y)=>x.offset-y.offset);
  let t=r.exact_source_utf8;
  for(const x of spans.slice().reverse()){ck(role+" exact repair old span "+x.offset,t.slice(x.offset,x.offset+x.before.length),x.before);t=t.slice(0,x.offset)+x.after+t.slice(x.offset+x.before.length);}
  ck(role+" exact repair regeneration",t,fresh.text);
  measured.push({role,original_target:index+1,source:r.source,original_receipt:rr.identity,source_catalog_index:r.source_catalog_index,status:r.status,invocations:r.invocations,original_binding:entry.binding_identity,original_binding_path:entry.binding_path,original_creation_commit:entry.commit,compiler_exit_code:1,wall_timeout:false,elapsed_seconds:r.stages.compile.elapsed_seconds,stdout:r.stages.compile.stdout_identity,stderr:r.stages.compile.stderr_identity,source_retained_consumed:true,fresh_successor:fresh.identity,exact_repair_delta:B[role+"_delta"].identity,new_entries:0,authority_kind:"NEW_FRESH_SOURCE_IDENTITY_NOT_ORIGINAL_RETRY"});
 }
 return{schema:"P196_FAMILY_REPAIR01_CONSUMED_ORIGINAL_HISTORY_V1",original_run:a.run,original_job:a.job,original_head:a.head,original_frozen_manifest:B.basis_manifest.identity,original_controller:B.basis_controller.identity,original_source_catalog:B.basis_catalog.identity,original_provider_catalog:B.basis_providers.identity,original_actual_authority:B.original_authority.identity,original_raw_admission:B.original_admission.identity,raw_admission_storage:"EXACT_RENDERER_TEXT_PLUS_ONE_FINAL_LF",original_summary:B.original_summary.identity,original_owner:m.owner_anchor,original_outcome_vector:s.targets.map(t=>({module:t.module,source:t.source,status:t.status,invocations:t.invocations,original_entry_present:t.original_entry!==null})),measured_repairs:measured,held_unselected:{source:c.sources[3].source_identity,status:s.targets[3].status,invocations:0,original_entry:null,original_global_binding_stays_held:true,not_selected_here:true},prior_accepted_target_not_replayed:c.sources[0].source_identity,new_profile:{all_four_fresh:true,continuations:0,source_file_overwrites:0,accepted_proof_replays:0},checks,qualification:"Pure saved-record/renderer/delta comparisons. No original endpoint, source claim, native action or Python execution."};
}
