function verifyGuard15(p){
 const {batch:b,cache:c,previous:prev,selection:s,metadata:m,files}=p;
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,d)=>JSON.stringify(norm(a))===JSON.stringify(norm(d));
 const pin=(a,d)=>!!a&&!!d&&["git_blob","bytes","sha256"].every(k=>a[k]===d[k]);
 const by=new Map(files.map(x=>[x.path,x])),j=path=>JSON.parse(by.get(path).content);
 const audit=t=>[...t.matchAll(/'([^']+)' (does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])/g)].map(x=>({declaration:x[1],axioms:x[2].startsWith("does not")?[]:x[3].split(",").map(y=>y.trim()).filter(Boolean)}));
 ck("original terminal run",m.id===52995894788&&m.run_number===1&&m.run_attempt===1&&m.status==="completed"&&m.conclusion==="failure"&&m.head_sha===p.activation);
 ck("batch run/head",b.run_id===m.id&&b.attempt===1&&b.head===p.activation);
 ck("manifest and selection",pin(b.manifest,p.manifest)&&pin(b.selection,p.selectionPin));
 ck("exact two source entries",b.source_compiler_invocations===2&&b.new_guard_source_compiler_invocations===2&&eq(b.results.map(x=>x.index),[0,2]));
 ck("exact one corrected type entry",b.imported_type_audit_compiler_invocations===1&&b.quarantined_imported_type_audit_compiler_invocations===1&&b.imported_type_audit_results.length===1);
 for(const k of ["dependency_cache_compiler_invocations","restored_provider_compiler_invocations","prior_passed_type_audit_reexecutions","quarantined_original_proof_recompilations","historical_objects_copied","historical_registry_or_ledger_writes"])ck("zero "+k,b[k]===0);
 ck("no automatic retry",b.automatic_retry_allowed===false);
 const prior=[...prev.restored_rows,...prev.verified_new_guard_objects.map(x=>({module:x.module,...x.fresh}))];
 ck("fifty-three copied providers",c.restored_rows.length===53&&b.prior_fresh_objects_copied===53&&prior.length===53);
 let bytes=0;for(const row of c.restored_rows){const old=prior.find(x=>x.module===row.module);ck("exact prior source/object "+row.module,pin(row.source,old?.source)&&pin(row.object,old?.object));bytes+=row.object.bytes;}
 ck("prior object bytes",bytes===42191024);
 for(const r of b.results){const spec=s.build_order.find(x=>x.index===r.index),base="source_"+r.index+"/",raw=j(base+"RECEIPT.json"),qr=j(base+"QUALIFIED_RECEIPT.json"),out=by.get(base+"STDOUT.txt");
  ck("selected full source "+r.module,eq(r.source,spec.source)&&pin(by.get(base+"SOURCE.lean.txt").pin,spec.source));
  ck("source receipts "+r.module,eq(raw,r.original)&&eq(qr,r));
  ck("actual source entry markers "+r.module,by.has(base+"SOURCE_CONSUMED.json")&&by.has(base+"PROCESS_STARTED.json"));
  ck("source failed, not adopted "+r.module,r.status==="REJECTED"&&r.usable_fresh_object===false&&raw.status==="REJECTED"&&raw.exit_code===1&&raw.adoptable_object===false&&raw.original_invocations===1);
  ck("raw source stdout bound "+r.module,raw.stdout.bytes===out.pin.bytes&&raw.stdout.sha256===out.pin.sha256);
  ck("actual elaboration errors retained "+r.module,/error:/.test(out.content)&&/sorryAx/.test(out.content));
  ck("no fresh driver for failed subject "+r.module,!by.has("source_"+r.index+"_public_types/AUDIT_ENTRY.json"));
 }
 ck("two explicit dependency-blocked sources",eq(b.uninvoked.map(x=>x.index),[1,3])&&b.uninvoked.every(x=>x.compiler_invocations===0&&x.status==="EXPLICIT_UNINVOKED"));
 for(const u of b.uninvoked){const spec=s.build_order.find(x=>x.index===u.index);ck("uninvoked identity "+u.module,pin(u.source,spec.source)&&u.module===spec.module&&!by.has("source_"+u.index+"/SOURCE_CONSUMED.json")&&!by.has("source_"+u.index+"/PROCESS_STARTED.json"));}
 ck("zero new qualified objects",c.verified_new_guard_objects.length===0);
 const q=b.quarantined_object_qualification,t=b.imported_type_audit_results[0],base="quarantined_restart_public_types/",old=p.held;
 ck("same held original source/object",pin(q.source,old.source)&&pin(q.object,old.object)&&q.object.git_blob==="9f04b6e177a1449b512df0d4365f5df54f4f53b5");
 ck("held object retained in raw stream",files.some(x=>pin(x.pin,q.object)));
 ck("original held source proof PASS",q.original_qualified_receipt.original.status==="PASS"&&q.original_qualified_receipt.original.exit_code===0&&eq(q.original_qualified_receipt,old.original_qualified_receipt||p.heldQualified));
 ck("type-only qualification",q.ready===true&&q.status==="PASS"&&q.proof_source_compiler_invocations===0&&q.provider_source_compiler_invocations===0&&q.original_proof_recompilations===0&&q.historical_qualification_overwritten===false);
 ck("cache qualification exact",eq(c.quarantined_object_qualification,q)&&c.prior_ready_object_count===54);
 ck("literal qualification receipt",eq(j("quarantined_guard14_restart/AUDIT_QUALIFICATION.json"),q));
 ck("actual corrected driver source",pin(t.source,p.correctedDriver)&&pin(by.get(base+"AUDIT.lean.txt").pin,p.correctedDriver)&&pin(j(base+"AUDIT_ENTRY.json").source,p.correctedDriver));
 ck("corrected audit actual PASS",t.status==="PASS"&&t.exit_code===0&&t.public_type_count===10&&t.original_subject_proof_recompilations===0&&t.accepted_provider_source_invocations===0&&eq(j(base+"RECEIPT.json"),t)&&eq(q.corrected_imported_type_audit,t));
 const ta=audit(by.get(base+"STDOUT.txt").content);
 ck("exact eight clean ordered type audits",ta.length===8&&eq(ta,t.printed_axioms)&&eq(ta.map(x=>x.declaration),p.expectedAudits)&&ta.every(x=>x.axioms.every(y=>["propext","Classical.choice","Quot.sound"].includes(y))));
 ck("fresh driver object exists",by.has(base+"Audit.olean")&&!/error:|sorryAx/.test(by.get(base+"STDOUT.txt").content));
 ck("type output exact digest",pin(by.get(base+"STDOUT.txt").pin,t.stdout)&&pin(by.get(base+"STDERR.txt").pin,t.stderr));
 ck("742 unique recovered stream files",files.length===742&&by.size===742);
 return{schema:"P196_ROOT_GUARD15_NATIVE_REVIEW_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,new_accepted_objects:0,newly_qualified_original_objects:1,accepted_module:q.module,failed_sources:b.results.map(x=>x.module),uninvoked_sources:b.uninvoked.map(x=>x.module),source_invocations:2,imported_type_invocations:1,provider_replay:0,original_source_replay:0};
}
