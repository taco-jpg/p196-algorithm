function reviewOriginal31(c,sha256,utf8){
 const checks=[];const ok=(name,pass)=>checks.push({name,passed:!!pass});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const recs=new Map(c.receipts.map(x=>[x.path,x]));const g=c.gate;
 ok("original gate exact pin",sha256(c.gate_text)==="8685b49d1f146cd4f8387cc67acde2982e83f0eef4b2ba0604151be79a75ec8c");
 ok("whole gate remains failed",g.status==="FAILED_INDIVIDUAL_RESULTS_PRESERVED");
 ok("45 frozen targets and80 audits requested",Array.isArray(g.requested_new_modules)&&g.requested_new_modules.length===45&&eq(g.requested_new_modules,c.manifest.targets.map(t=>t.module))&&g.requested_endpoint_audits===80&&c.manifest.targets.length===45);
 ok("exact original run/head/attempt",c.root_review.run===51765564354&&c.root_review.job===160030557938&&c.root_review.head==="d3c742cb6c50ffeeef4e63277ffe66cbcfbc6687"&&c.root_review.attempt===1);
 ok("single completed original archive identity",c.custody.artifact.id===17841401048&&c.custody.artifact.size_bytes===392606497&&c.custody.artifact.sha256==="e23e0e9fad79383189fa880d72e9e131785cd479d4c2cb3e64d97e0277cab848"&&c.root_review.archive.id===17841401048);
 ok("archive independent CRC remains pending",c.root_review.archive.local_zip_crc_and_member_extraction==="PENDING_OFFLINE_EXECUTOR"&&c.root_review.archive.library_saved===false);
 ok("28 published original full receipts",recs.size===28);
 for(const r of c.receipts){ok(r.path+": exact published size",utf8(r.text).length===r.utf8_bytes);ok(r.path+": exact readback hash",sha256(r.text)===r.sha256);}
 const intake=recs.get("intake.json").json,prep=recs.get("prepare_status.json").json,reuse=recs.get("reuse_prepare_status.json").json,staticR=recs.get("static_review_validation.json").json;
 ok("actual444 intake receipt exact",sha256(recs.get("intake.json").text)===g.intake_receipt_sha256&&g.intake_receipt_sha256===c.root_review.intake_sha256);
 ok("actual plan SHA consistent",g.plan_sha256===prep.plan_sha256&&g.plan_sha256===c.root_review.original_plan_sha256);
 ok("444 existing pairs unchanged",g.accepted_object_pairs_unchanged===444&&intake.reused_pair_count===444&&prep.exact_reused_pairs===444&&reuse.exact_reused_pairs===444);
 ok("zero accepted proof execution",g.accepted_dependency_compilations_in_this_gate===0&&g.accepted_dependency_replays===0&&intake.accepted_source_compilations===0&&intake.accepted_object_replays===0&&prep.accepted_to_compile===0&&prep.accepted_replays===0);
 ok("actual hosted source static gate",staticR.status==="PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"&&staticR.accepted_pairs===444&&staticR.new_modules===45&&staticR.endpoints===80&&staticR.input_files===866);
 ok("reviewed444 adapter and core ran",intake.controller_sha256===c.adapter444_sha&&intake.observed_core_sha256===c.core444_sha&&intake.cohort_binding_sha256===c.config444_sha);
 ok("same original439 accepted manifest preserved",intake.accepted_manifest_sha256===reuse.accepted_manifest_sha256);
 const targetMap=new Map(c.manifest.targets.map(x=>[x.module,x])),prior=new Map(c.core444.pairs.map(x=>[x.module,x])),got=new Map(c.core461.pairs.map(x=>[x.module,x]));
 ok("no duplicate original/final modules",targetMap.size===45&&prior.size===444&&got.size===461);
 const passed=[],failed=[],blocked=[];let endpoints=0;const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
 for(const t of g.targets){
  const s=targetMap.get(t.module);ok(t.module+": frozen source and endpoints",!!s&&s.source_sha256===t.source_sha256&&eq(s.endpoints,t.endpoints));ok(t.module+": not previously accepted",!prior.has(t.module));
  if(t.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS"){blocked.push(t.module);ok(t.module+": blocked never accepted",!got.has(t.module));ok(t.module+": actual missing dependencies retained",Array.isArray(t.missing_imports)&&t.missing_imports.length>0);continue;}
  const marker="/p196_exact444_completion31/";const p=t.builder_receipt.split(marker)[1];const r=recs.get(p);ok(t.module+": exact builder receipt hash",!!r&&r.sha256===t.builder_receipt_sha256);
  if(!r)continue;const b=r.json;ok(t.module+": exact source snapshot identity",b.module===t.module&&b.source_sha256===s.source_sha256&&b.source_unchanged===true&&b.source_snapshot.endsWith("/source.lean"));
  if(t.status==="FAILED_NOT_ACCEPTED"){failed.push(t.module);ok(t.module+": failed excluded",b.passed===false&&!got.has(t.module));ok(t.module+": original compile nonzero",b.steps[0].name==="compile"&&b.steps[0].exit_code!==0);const f=c.failure_index[t.module];ok(t.module+": exact retained failure log",!!f&&f.source_sha256===b.source_sha256&&f.receipt_sha256===r.sha256&&f.compile_log_sha256===b.steps[0].log_sha256);continue;}
  ok(t.module+": recognized original success",t.status==="PASSED");passed.push(t);endpoints+=t.endpoints.length;
  ok(t.module+": successful unchanged source",b.passed===true&&b.source_unchanged===true&&b.axiom_audit_passed===true);
  ok(t.module+": compile and official replay each exit0",b.steps.length===2&&b.steps[0].name==="compile"&&b.steps[0].exit_code===0&&b.steps[1].name==="official_kernel_replay"&&b.steps[1].exit_code===0);
  const cm=b.steps[0].command,rm=b.steps[1].command;ok(t.module+": exact object compile/replay module",cm.includes("-j1")&&cm.includes("-o")&&cm.some(x=>x.endsWith("/"+t.module.replace(/\./g,"/")+".olean"))&&rm.length===2&&rm[1]===t.module);
  ok(t.module+": original native binary pins",b.lean_sha256===intake.lean_sha256&&b.checker_sha256===intake.checker_sha256);
  ok(t.module+": exact accepted source/object tuple",!!got.get(t.module)&&got.get(t.module).source_sha256===b.source_sha256&&got.get(t.module).object_sha256===b.olean_sha256&&b.olean_sha256===t.object_sha256&&eq(got.get(t.module).imports,s.imports));
  ok(t.module+": exact public endpoint inventories",eq(Object.keys(b.axioms).sort(),[...t.endpoints].sort())&&eq(Object.keys(t.imported_endpoint_axioms).sort(),[...t.endpoints].sort()));
  ok(t.module+": original imported audit exit0",t.imported_endpoint_audit.exit_code===0&&t.imported_endpoint_audit.error_class===null&&t.imported_endpoint_audit.command.includes("-j1"));
  for(const ep of t.endpoints){ok(ep+": only allowed source and imported axioms",b.axioms[ep].every(a=>allowed.has(a))&&t.imported_endpoint_axioms[ep].every(a=>allowed.has(a)));ok(ep+": original imported inventory agrees",eq([...b.axioms[ep]].sort(),[...t.imported_endpoint_axioms[ep]].sort()));}
 }
 ok("exact original17passes28audits6fails22blocked",passed.length===17&&endpoints===28&&failed.length===6&&blocked.length===22&&g.new_objects_checked===17&&g.endpoint_audits_checked===28);
 ok("failed and blocked arrays retain original order",eq(failed,g.failed_modules)&&eq(blocked,g.blocked_modules));
 ok("exact gate passes copied to published new17",eq(passed,c.new17));
 const union=[...c.core444.pairs,...passed.map(t=>({imports:targetMap.get(t.module).imports,module:t.module,object_sha256:t.object_sha256,source_sha256:t.source_sha256}))];
 const tuple=x=>({module:x.module,source_sha256:x.source_sha256,object_sha256:x.object_sha256,imports:x.imports});
 ok("independently derived ordered444+17 exact461",eq(union.map(tuple),c.core461.pairs.map(tuple)));
 for(const p of c.core444.pairs)ok(p.module+": prior tuple unchanged",eq(tuple(p),tuple(got.get(p.module))));
 for(const p of c.core461.pairs)ok(p.module+": imports close within exact461",p.imports.every(x=>!x.startsWith("P196.")||got.has(x)));
 ok("Root core binds actual444 predecessor",c.core461.previous_accepted_count===444&&c.core461.previous_core_sha256===c.core444_sha);
 ok("Root core binds original31 gate and archive",c.core461.original_gate_receipt_sha256===sha256(c.gate_text)&&c.core461.original_artifact===17841401048&&c.core461.original_artifact_sha256==="e23e0e9fad79383189fa880d72e9e131785cd479d4c2cb3e64d97e0277cab848");
 ok("Root report exact17 and28 with failed whole gate",c.root_review.new_objects===17&&c.root_review.endpoint_audits===28&&c.root_review.whole_gate_passed===false);
 ok("no own proof or P196 decision credit",g.p196_decided===false&&c.root_review.p196_decided===false);
 return{schema:"p196-original31-independent-env-terminal-review-data/v1",status:checks.every(x=>x.passed)?"PASS":"REJECT",execution:"FUNCTIONS_V8_PUBLISHED_ORIGINAL_RECEIPTS_SOURCE_BINDINGS_AND_ORDERED_TUPLES_ONLY",checks,check_count:checks.length,derived_count:union.length,derived_passes:passed.length,derived_endpoint_audits:endpoints,failed,blocked,original_job_log_refetched:false,archive_member_bytes_independently_read:false,limitations:"Original stdout framing is adopted from Root's published extraction. Individual source/object and log digests are checked against original receipts and exact frozen source bindings; ZIP bytes/CRC and executable objects were not read or replayed.",counters:{native:0,compiler:0,checker:0,prepare:0,read_intake:0,object_reads:0,artifact_transfers:0,job_log_api_fetches:0,ref_updates:0}};
}
