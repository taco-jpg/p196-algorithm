function verifyObservationOriginalOutcome(records,specs,manifest,manifestIdentity,summary,metadata,H){
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),checks=[];
 const c=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,pass:true});};
 const bindings=["d44bc2f3f00d6cbcd4678989b7766c812df22d94","21d5e478cb39eb1ccdc7483aabad525c469447e2","e8c90babef4688cb40e144815dc034fa53808363"];
 for(let i=0;i<3;i++){
  const r=records[i].data,s=specs[i],p="Part"+(i+1)+": ";
  c(p+"complete source and receipt identities",eq(H(records[i].raw),records[i].identity)&&eq(H(r.exact_source_utf8),s.source)&&eq(r.source,s.source)&&eq(r.source_after,s.source));
  c(p+"catalog and frozen manifest",eq(r.source_catalog,manifest.source_catalog)&&eq(r.input_manifest,manifestIdentity));
  c(p+"literal imports scope and entry",eq(r.imports,s.imports)&&r.verification_scope===s.verification_scope&&r.proof_claim===s.proof_claim&&r.entry_kind===s.entry_kind);
  c(p+"one entry and zero accepted-provider execution",r.invocations===1&&r.accepted_provider_compiles===0&&r.accepted_provider_replays===0&&r.source_entry_claim_created_by_runner===false);
  c(p+"original create authority retained",r.original_entry.binding_identity.git_blob===bindings[i]&&r.original_entry.created_by_this_controller===false&&r.original_entry.readback_complete===true&&r.original_entry.repository_write_by_runner===false);
  c(p+"same exact runtime and dependencies",eq(r.runtime_integrity_before,r.runtime_integrity_after)&&r.runtime_integrity_before.status==="EXACT"&&r.provider_source_objects_unchanged===true);
  c(p+"ordinary source contains no prohibited proof declaration",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(r.exact_source_utf8.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  c(p+"expected full types and zero reports",eq(r.expected_existing_api_type_checks,s.type_checks)&&r.expected_public_theorem_audits===0&&r.expected_imported_axiom_reports===0&&s.audits.length===0);
  for(const [name,stage]of Object.entries(r.stages)){
   c(p+name+" complete stdout",eq(H(stage.stdout),stage.stdout_identity));
   c(p+name+" complete stderr",eq(H(stage.stderr),stage.stderr_identity));
   c(p+name+" actual collected process",stage.process_created===true&&stage.status==="COLLECTED"&&stage.wall_timeout===false);
  }
  for(const kind of ["compile_carrier","final_carrier"]){
   const a=r[kind],x=metadata.artifacts.artifacts.find(v=>v.id===a.artifact_id);
   c(p+kind+" exact original artifact",!!x&&x.name===a.artifact_name&&x.size_in_bytes===a.outer_archive.bytes&&x.digest==="sha256:"+a.outer_archive.sha256&&x.workflow_run.id===53274748524&&x.workflow_run.head_sha===r.source_commit);
  }
  if(i<2){
   c(p+"all three native gates pass",r.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&r.verification_status===r.status&&Object.keys(r.stages).length===3&&Object.values(r.stages).every(x=>x.exit_code===0&&x.stderr===""));
   c(p+"default official same-module replay",r.stages.official_checker.argv.length===3&&r.stages.official_checker.argv[1]==="-v"&&r.stages.official_checker.argv[2]===r.module&&r.stages.official_checker.stdout==="replaying "+r.module+"\n");
   c(p+"single exact compiled object",r.object_versions.length===1&&r.object_versions[0].stage==="compile"&&eq(r.object_versions[0].identity,r.object));
   c(p+"exact zero-report inline and imported audit",r.inline_axiom_audit.passed&&r.imported_axiom_audit.passed&&eq(r.inline_axiom_audit.reports,[])&&eq(r.imported_axiom_audit.reports,[]));
   c(p+"literal complete imported driver",eq(H(r.imported_audit_source_utf8),s.imported_driver)&&eq(r.imported_api_type_checks.source,s.imported_driver));
   c(p+"all reviewed imported types accepted",r.imported_api_type_checks.passed&&eq(r.imported_api_type_checks.names,s.type_checks)&&s.type_checks.length===s.imported_type_bindings.length);
   for(const t of s.imported_type_bindings)c(p+"complete literal type "+t.qualified_name,r.imported_audit_source_utf8.includes(t.command));
   c(p+"all exact named diagnostic declarations observed",s.diagnostic_names.every(n=>r.stages.compile.stdout.split("\n").some(l=>l.startsWith(n+" ")||l.startsWith(n+"\t"))));
  }else{
   c(p+"measured compile memory rejection",r.status==="COMPILE_OR_INLINE_AUDIT_REJECTED"&&Object.keys(r.stages).join(",")==="compile"&&r.stages.compile.exit_code===1&&r.stages.compile.stderr==="INTERNAL PANIC: out of memory\n");
   c(p+"no accepted object or later gate",!r.object&&!r.object_versions&&!r.imported_api_type_checks&&!r.imported_axiom_audit);
   c(p+"first zero-entry continuation consumed once",r.original_run_source_native_entries===0&&r.maximum_total_selected_source_native_entries===1&&r.recursive_continuation===false);
  }
  if(i>0){
   const q=r.original_entry.resolved_project_providers_before_entry,prior=records[i-1];
   c(p+"same original earlier full PASS dependency",q.length===1&&q[0].module===prior.data.module&&eq(q[0].source,prior.data.source)&&eq(q[0].object,prior.data.object)&&eq(q[0].final_local_receipt,prior.identity)&&q[0].resolution==="SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED");
  }
 }
 c("116 complete imported type checks",summary.verified_existing_imported_api_audits===116);
 c("zero accepted-provider recompilation or replay",summary.accepted_provider_compiles===0&&summary.accepted_provider_replays===0&&summary.original_202_reentry===false);
 c("finite-prefix qualification",summary.canonical_new_mathematics_credit===0&&summary.p196_impossibility_claims===0&&summary.finite_observer_results_do_not_establish_P196===true);
 return{schema:"ROOT361_OBSERVATION_ORIGINAL_RECEIPTS_EXACT_OUTCOME_CHECKS_V1",comparisons:checks.length,checks,full_types:116,accepted_parts:[1,2],rejected_parts:[3],original_endpoint_recalled:false};
}
