function verifyHeldOriginalJoins(I,H){
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const checks=[],ck=(name,v)=>{checks.push({name,passed:!!v});if(!v)throw Error(name);};
 const parse=s=>Array.from(s.matchAll(/'([^']+)' depends on axioms:\s*\[([\s\S]*?)\]/g),m=>({name:m[1],axioms:m[2].split(",").map(x=>x.trim()).filter(Boolean)}));
 const root="/home/runner/work/_temp/original196-quiet-gap-held-driver-two-current33-artifact-only-53337555885";
 ck("exact first completed original audit run",I.run.id===53337555885&&I.run.run_attempt===1&&I.run.run_number===1&&I.run.head_sha==="419d151bc55e116e0f8a295257156f8a0011abf1"&&I.run.status==="completed"&&I.run.conclusion==="success");
 ck("exact original completed job",I.job.id===165182247659&&I.job.run_id===I.run.id&&I.job.head_sha===I.run.head_sha&&I.job.status==="completed"&&I.job.conclusion==="success");
 ck("Root frozen audit-only scope",I.manifest.status==="ROOT_FROZEN_FOR_ONE_EXECUTION"&&I.manifest.audit_only_scope.source_compiler_invocations===0&&I.manifest.audit_only_scope.official_checker_invocations===0&&I.manifest.audit_only_scope.held_subjects===2);
 ck("actual summary counts",I.summary.status==="PASS"&&I.summary.corrected_imported_driver_invocations===2&&I.summary.verified_imported_full_types===14&&I.summary.verified_imported_axiom_reports===11&&I.summary.qualified_provider_count===33);
 for(const s of I.catalog.subjects){
  const r=I.results[s.index],old=I.originals[s.index],name=s.module+" ";
  ck(name+"actual receipt frame identity",eq(H(I.frames[r.record_path].raw),I.frames[r.record_path].identity));
  ck(name+"exact original source and object",[r.source,r.object].every((x,i)=>eq(x,[s.source,s.object][i]))&&eq(old.source,r.source)&&eq(old.object,r.object)&&old.module===s.module&&r.module===s.module);
  ck(name+"complete source bytes",old.exact_source_utf8===s.full_source_utf8&&eq(H(s.full_source_utf8),s.source));
  ck(name+"original successful source and kernel",old.invocations===1&&old.stages.compile.exit_code===0&&!old.stages.compile.wall_timeout&&old.stages.official_checker.exit_code===0&&!old.stages.official_checker.wall_timeout&&old.compile_preserved_before_checker===true);
  ck(name+"original rejection preserved",old.status==="IMPORTED_AXIOM_AUDIT_REJECTED"&&old.stages.imported_axiom_audit.exit_code===1&&r.original_status===old.status&&r.original_imported_driver_exit===1);
  ck(name+"original accepted inline axioms",old.inline_axiom_audit.passed===true&&eq(old.inline_axiom_audit.reports.map(x=>x.name),s.exact_ordered_inline_audits)&&old.inline_axiom_audit.reports.every(x=>x.axioms.every(a=>I.manifest.allowed_axioms.includes(a))));
  ck(name+"exact reviewed namespace-only driver",eq(r.corrected_driver,s.corrected_driver)&&eq(H(s.corrected_driver_utf8),s.corrected_driver)&&s.original_driver_utf8.slice(0,s.correction.offset)+s.correction.insert+s.original_driver_utf8.slice(s.correction.offset)===s.corrected_driver_utf8);
  ck(name+"all unchanged complete type commands",s.full_imported_type_assertions.length===[8,6][s.index-1]&&s.full_imported_type_assertions.every(t=>s.original_driver_utf8.includes(t.command)&&s.corrected_driver_utf8.includes(t.command)));
  ck(name+"actual one corrected process",r.invocations===1&&r.process.process_created===true&&r.process.status==="COLLECTED"&&r.process.exit_code===0&&!r.process.wall_timeout&&r.process.elapsed_seconds<=1200);
  ck(name+"exact driver argv/cwd",eq(r.process.argv,[root+"/lean-4.19.0-linux/bin/lean","-j","1","-o","HeldAudit"+s.index+".olean","HeldAudit"+s.index+".lean"])&&r.process.cwd===root+"/context");
  for(const stream of ["stdout","stderr"])ck(name+"actual complete "+stream,eq(H(r.process[stream]),r.process[stream+"_identity"]));
  ck(name+"independent parsed reports",eq(parse(r.process.stdout),r.audit.reports));
  ck(name+"exact ordered permitted audits",r.audit.passed===true&&eq(r.audit.expected,s.exact_ordered_imported_audits)&&eq(r.audit.reports.map(x=>x.name),s.exact_ordered_imported_audits)&&r.audit.reports.every(x=>x.axioms.every(a=>I.manifest.allowed_axioms.includes(a))));
  ck(name+"actual full type checks",r.full_type_check.passed===true&&r.full_type_check.statement_bytes_unchanged_from_original_driver===true&&eq(r.full_type_check.names,s.imported_type_check_names)&&eq(r.full_type_check.driver,s.corrected_driver));
  ck(name+"unchanged official runtime",eq(r.runtime_before,r.runtime_after)&&r.runtime_before.status==="EXACT"&&r.runtime_before.standard_object_count===1471&&r.runtime_before.lean_sha256===I.manifest.runtime.lean_binary_sha256&&eq(r.runtime_before.standard_catalog,I.manifest.standard_object_catalog)&&r.runtime_before.checker_identity===null);
  ck(name+"same source/kernel runtime",old.runtime_integrity_before.lean_sha256===r.runtime_before.lean_sha256&&eq(old.runtime_integrity_before.standard_catalog,r.runtime_before.standard_catalog));
  ck(name+"unchanged original object and copies",r.original_object_unchanged===true&&r.qualified_provider_count_after===33&&r.providers_unchanged===true);
  ck(name+"held source absent and object unmounted",r.held_source_installed===false&&r.held_object_unmounted===true);
  ck(name+"zero repeated source or kernel work",["source_compiler_invocations","official_checker_invocations","accepted_provider_compiles","accepted_provider_replays","new_source_entry_bindings","held_subjects_promoted_to_providers"].every(k=>r[k]===0));
  ck(name+"exact original custody joins",eq(r.original_receipt,s.original_receipt)&&eq(H(I.original_texts[s.index]),s.original_receipt)&&eq(r.physical_custody,s.physical_custody));
  ck(name+"actual successful audit status",r.status==="PASS_ORIGINAL_OBJECT_CORRECTED_IMPORTED_TYPES_AND_AXIOMS"&&r.verification_status===r.status&&r.run===String(I.run.id)&&r.head===I.run.head_sha);
  const c=r.final_carrier,a=I.artifacts.artifacts.find(a=>a.id===c.artifact_id);
  ck(name+"exact immutable original audit carrier",!!a&&!a.expired&&a.name===c.artifact_name&&a.workflow_run.id===I.run.id&&a.workflow_run.head_sha===I.run.head_sha&&a.digest==="sha256:"+c.outer_archive.sha256&&a.size_in_bytes===c.outer_archive.bytes&&c.immutable_overwrite===false&&c.transport.exit_code===0&&!c.transport.wall_timeout);
  ck(name+"summary retains same subject",eq(I.summary.subjects[s.index-1].source,r.source)&&eq(I.summary.subjects[s.index-1].object,r.object)&&I.summary.subjects[s.index-1].status===r.status);
 }
 return{schema:"P196_ROOT_TWO_HELD_ORIGINAL_OBJECT_ADOPTION_CHECKS_V1",checks,passed:checks.every(x=>x.passed),P196:"OPEN"};
}
