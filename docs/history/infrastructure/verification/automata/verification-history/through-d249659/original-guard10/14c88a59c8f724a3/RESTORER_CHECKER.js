function checkGuard10Restore(ctx,H) {
 const out=[];const ck=(name,pass)=>out.push({name,pass:!!pass});
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const d=ctx.descriptor,inv=ctx.inventory,review=ctx.review,accept=ctx.acceptance;
 const indexed=Object.fromEntries(inv.files.map(x=>[x.path,{git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}]));
 const raw=item=>{ck(item.path+" custody identity",eq(indexed[item.path],item.pin));const s=ctx.raw[item.pin.git_blob];if(typeof s!=="string")throw Error("Missing text "+item.path);ck(item.path+" complete raw identity",eq(H.textPin(s),item.pin));return s;};
 const j=item=>JSON.parse(raw(item));
 const scan=s=>[...s.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs)].map(x=>({declaration:x[1],axioms:x[2]===undefined?[]:x[2].split(",").map(t=>t.trim()).filter(Boolean)}));
 ck("Exact original Guard9 run",eq(d.original_run,{run_id:52964289516,job_id:163984453130,head:"bff5c1d84ff418e104af099a7d8c7ed05429f2c8",attempt:1}));
 ck("Inventory exact count and bytes",inv.counts.files===426&&inv.files.length===426&&new Set(inv.files.map(x=>x.path)).size===426&&inv.files.reduce((s,x)=>s+x.bytes,0)===4352407);
 ck("Inventory complete and original identity",inv.status==="COMPLETE_ALL_ORIGINAL_RAW_BYTES_VERIFIED_REMOTE"&&inv.run===d.original_run.run_id&&inv.job===d.original_run.job_id&&inv.head===d.original_run.head);
 ck("Root review exact complete result",review.status==="THREE_FRESH_PASS_AND_SAME_OBJECT_FINITE21_PASS_THIRD_REJECTED_TRANSFER_UNINVOKED"&&review.open_findings.length===0&&review.checks.length===71&&review.checks.every(x=>x.pass));
 ck("Root review and acceptance exact",eq(review.accepted,accept.accepted)&&eq(accept.custody_review,d.root_custody_review)&&eq(accept.inventory,d.inventory)&&accept.quarantined.length===0);
 ck("Accepted pool31 exact",eq(accept.qualified_pool,{objects:31,bytes:33188632,source_audits:338,imported_public_types:275}));
 const controls=Object.fromEntries(Object.entries(d.control_members).map(([k,x])=>[k,j(x)]));
 const b=controls.batch,c=controls.cache,m=controls.manifest;
 ck("Exact executed manifest and selection",eq(b.manifest,d.original_manifest)&&eq(b.selection,d.original_selection)&&eq(controls.authority.manifest,d.original_manifest)&&eq(controls.authority.selection,d.original_selection));
 ck("Exact activation controller and authority",eq(controls.activation.controller,d.original_controller)&&eq(controls.activation.authority,d.original_authority));
 ck("Original source dispositions literal",eq(b.results.map(x=>[x.index,x.status]),[[0,"PASS"],[1,"PASS"],[2,"PASS"],[3,"REJECTED"]])&&eq(b.uninvoked.map(x=>[x.index,x.status,x.compiler_invocations]),[[4,"EXPLICIT_UNINVOKED",0]]));
 ck("Original invocation counts literal",b.source_compiler_invocations===4&&b.imported_type_audit_compiler_invocations===4&&b.quarantined_imported_type_audit_compiler_invocations===1&&b.restored_provider_compiler_invocations===0&&b.quarantined_original_proof_recompilations===0);
 ck("Cache original copied and fresh counts",c.restored_rows.length===27&&c.copied_dependency_count===27&&c.prior_ready_object_count===28&&c.verified_new_guard_objects.length===3);
 ck("Guard9 qualified quarantine exact",eq(c.quarantined_object_qualification,b.quarantined_object_qualification));
 ck("Restorer whole inverse forward",ctx.operations.reduce((s,op)=>{ck("helper forward region "+op.at_utf16,s.slice(op.at_utf16,op.at_utf16+op.before.length)===op.before);return s.slice(0,op.at_utf16)+op.after+s.slice(op.at_utf16+op.before.length);},ctx.parent_helper)===ctx.helper);
 ck("Restorer whole inverse reverse",ctx.operations.slice().reverse().reduce((s,op)=>{ck("helper reverse region "+op.at_utf16,s.slice(op.at_utf16,op.at_utf16+op.after.length)===op.after);return s.slice(0,op.at_utf16)+op.before+s.slice(op.at_utf16+op.after.length);},ctx.helper)===ctx.parent_helper);
 ck("Current helper distinct symbol",ctx.helper.startsWith("def restore_original_guard9_passes(m,imports,prior_ready):"));
 ck("Historical descriptor old_driver is a bare pin",typeof ctx.old_quarantine.old_driver.git_blob==="string"&&!Object.hasOwn(ctx.old_quarantine.old_driver,"source"));
 ck("Historical original receipt source equals bare old_driver",eq(ctx.old_rejected_audit.source,ctx.old_quarantine.old_driver));
 ck("Corrected helper uses exact bare projection",ctx.helper.includes('old_audit["source"]==old_descriptor["old_driver"] and')&&!ctx.helper.includes('old_descriptor["old_driver"]["source"]'));
 ck("Only the demonstrated helper projection changed",ctx.projection.complete_before.replace('old_audit["source"]==old_descriptor["old_driver"]["source"]','old_audit["source"]==old_descriptor["old_driver"]')===ctx.helper&&ctx.projection.complete_after===ctx.helper&&ctx.projection.operations.length===1);

 ck("Current helper has no source/process entry",!/\b(?:Popen|subprocess|invoke_original_guard|import_type_audit|install_runtime)\s*\(/.test(ctx.helper));
 const ready=new Map(ctx.prior_providers.map(x=>[x.module,x]));
 ck("Exact27 old provider nodes",ready.size===27);
 let sourceAuditCount=0,typeCount=0;
 for(const [position,row] of d.rows.entries()) {
  ck(row.module+" exact admitted dictionary",Object.entries(accept.accepted[position]).every(([k,v])=>eq(row[k],v)));
  ck(row.module+" object inventory pin",eq(indexed[row.evidence.object.path],row.object)&&eq(row.evidence.object.pin,row.object));
  const r=Object.fromEntries(Object.entries(row.evidence).filter(([k])=>k!=="object").map(([k,x])=>[k,raw(x)]));
  const t=Object.fromEntries(Object.entries(row.type_evidence).map(([k,x])=>[k,raw(x)]));
  const proof=JSON.parse(r.receipt),qualified=JSON.parse(r.qualified_receipt),consumed=JSON.parse(r.consumed),started=JSON.parse(r.process_started),audit=JSON.parse(t.receipt),entry=JSON.parse(t.entry);
  ck(row.module+" proof actualPASS",proof.status==="PASS"&&proof.exit_code===0&&proof.adoptable_object===true&&proof.original_invocations===1&&proof.new_guard_source_compiler_invocations===1&&proof.dependency_cache_compiler_invocations===0);
  ck(row.module+" exact proof source/object",eq(proof.source,row.source)&&eq(proof.candidate_object,row.object)&&proof.module===row.module);
  ck(row.module+" consumed target unchanged",eq(consumed.target,row.original_target)&&consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed.reentry_allowed===false&&started.source.git_blob===row.source.git_blob);
  ck(row.module+" original source hash",eq(H.textPin(r.source),row.source));
  ck(row.module+" source stream identities",eq({bytes:H.textPin(r.stdout).bytes,sha256:H.textPin(r.stdout).sha256},proof.stdout)&&r.stderr===""&&proof.stderr.bytes===0);
  ck(row.module+" full ordered source audits",eq(scan(r.stdout),proof.printed_axioms)&&eq(scan(r.stdout).map(x=>x.declaration),row.audits)&&!r.stdout.includes("sorryAx"));
  ck(row.module+" allowed source axioms",scan(r.stdout).every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
  ck(row.module+" actual typePASS no source replay",audit.status==="PASS"&&audit.exit_code===0&&audit.public_type_count===row.imported_public_type_count&&audit.original_subject_proof_recompilations===0&&audit.accepted_provider_source_invocations===0);
  ck(row.module+" exact type source/streams",eq(H.textPin(t.source),row.type_descriptor.source)&&eq(H.textPin(t.stdout),audit.stdout)&&eq(H.textPin(t.stderr),audit.stderr)&&t.stderr==="");
  ck(row.module+" full ordered type audits",eq(scan(t.stdout),audit.printed_axioms)&&eq(scan(t.stdout).map(x=>x.declaration),row.type_descriptor.audits)&&scan(t.stdout).every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
  ck(row.module+" same type entry",eq(entry.source,audit.source)&&eq(entry.command,audit.command)&&entry.automatic_retry_allowed===false);
  ck(row.module+" actual type receipt in batch",b.imported_type_audit_results.some(x=>eq(x,audit)));
  if(position<3) {
   ck(row.module+" exact original new target",eq(row.original_target,m.build_order[row.index])&&eq(row.type_descriptor,m.new_source_public_type_audits[row.index]));
   ck(row.module+" original qualified receipt exact",eq(qualified,b.results[position])&&eq(qualified.original,proof)&&eq(qualified.imported_type_audit,audit)&&qualified.usable_fresh_object===true);
   ck(row.module+" exact cached object",eq(c.verified_new_guard_objects[position],{module:row.module,fresh:{index:row.index,source:row.source,object:row.object,origin:"ORIGINAL_GUARD9_SOURCE_BUILD"}}));
  } else {
   const hist=j(row.historical_qualification),ot=Object.fromEntries(Object.entries(row.historical_type_evidence).map(([k,x])=>[k,raw(x)])),oa=JSON.parse(ot.receipt),oe=JSON.parse(ot.entry);
   ck("Finite21 distinct origins retained",row.source_origin_run===52959955222&&row.imported_type_origin_run===52964289516);
   ck("Finite21 original qualification remains rejected",hist.status==="IMPORT_TYPE_AUDIT_REJECTED"&&hist.usable_fresh_object===false&&eq(hist.original,proof)&&eq(hist.imported_type_audit,oa));
   ck("Finite21 historical rejected driver retained",oa.status==="REJECTED"&&oa.exit_code===1&&eq(H.textPin(ot.source),oa.source)&&eq(H.textPin(ot.stdout),oa.stdout)&&eq(H.textPin(ot.stderr),oa.stderr)&&eq(oe.command,oa.command));
   ck("Finite21 current qualified dictionary exact",eq(qualified,b.quarantined_object_qualification)&&qualified.status==="PASS"&&qualified.ready===true&&eq(qualified.object,row.object)&&eq(qualified.original_qualified_receipt,hist)&&eq(qualified.corrected_imported_type_audit,audit));
   ck("Finite21 no source replay or overwrite",qualified.original_proof_recompilations===0&&qualified.proof_source_compiler_invocations===0&&qualified.provider_source_compiler_invocations===0&&qualified.historical_qualification_overwritten===false);
  }
  const imports=[...r.source.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  ck(row.module+" exact restored import order",eq(imports,row.imports)&&imports.every(x=>ready.has(x)||["Std","Lean"].includes(x))&&!ready.has(row.module));
  ready.set(row.module,row);sourceAuditCount+=row.source_audit_count;typeCount+=row.imported_public_type_count;
 }
 ck("Combined31 exact object bytes",ready.size===31&&[...ready.values()].reduce((s,x)=>s+x.object.bytes,0)===33188632);
 ck("Four copied object audit totals",sourceAuditCount===26&&typeCount===37);
 ck("No custody binary acquired or code evaluated",ctx.binary_acquisitions===0&&ctx.controller_or_source_invocations===0);
 return {schema:"P196_GUARD10_GUARD9_RESTORATION_TEXT_CHECKS_V1",comparisons:out.length,checks:out,failed:out.filter(x=>!x.pass),execution_scope:"JS text/JSON and identities only; no Python/Lean/helper/runtime evaluation or binary acquisition."};
}