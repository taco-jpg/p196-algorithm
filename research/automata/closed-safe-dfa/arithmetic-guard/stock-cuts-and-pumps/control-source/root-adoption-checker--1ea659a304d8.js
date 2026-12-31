function verifyGuard18(p){
 const {batch:b,cache:c,previous:prev,previousNew,selection:s,metadata:m,files}=p;
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(x,y)=>JSON.stringify(norm(x))===JSON.stringify(norm(y));
 const pin=(x,y)=>!!x&&!!y&&["git_blob","bytes","sha256"].every(k=>x[k]===y[k]);
 const by=new Map(files.map(x=>[x.path,x])),j=path=>JSON.parse(by.get(path).content);
 const audit=t=>[...t.matchAll(/'([^']+)' (does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])/g)].map(x=>({declaration:x[1],axioms:x[2].startsWith("does not")?[]:x[3].split(",").map(y=>y.trim()).filter(Boolean)}));
 const clean=rows=>rows.every(x=>x.axioms.every(y=>["propext","Classical.choice","Quot.sound"].includes(y)));
 ck("original terminal run",m.id===p.runId&&m.run_number===1&&m.run_attempt===1&&m.status==="completed"&&m.head_sha===p.activation);
 ck("batch run/head",b.run_id===m.id&&b.attempt===1&&b.head===p.activation);
 ck("manifest and selection",pin(b.manifest,p.manifest)&&pin(b.selection,p.selectionPin));
 ck("fixed source partition",eq([...b.results,...b.uninvoked].map(x=>x.index).sort((x,y)=>x-y),[0,1,2,3,4]));
 ck("actual source entries",b.source_compiler_invocations===b.results.length&&b.new_guard_source_compiler_invocations===b.results.length);
 ck("actual current type entries",b.imported_type_audit_compiler_invocations===b.imported_type_audit_results.length);
 for(const k of ["dependency_cache_compiler_invocations","restored_provider_compiler_invocations","prior_passed_type_audit_reexecutions","quarantined_original_proof_recompilations","historical_objects_copied","historical_registry_or_ledger_writes","quarantined_imported_type_audit_compiler_invocations","quarantined_original_objects_copied"])ck("zero "+k,b[k]===0);
 ck("no automatic retry",b.automatic_retry_allowed===false);
 const prior=[...prev.restored_rows,...previousNew];
 ck("sixty-two native copied providers",c.native_restored_rows.length===62&&b.prior_fresh_objects_copied===62&&prior.length===62);
 ck("eighty-three total copied providers",c.restored_rows.length===83&&c.prior_ready_object_count===83&&c.copied_dependency_count===83);
 let bytes=0;for(const row of c.native_restored_rows){const old=prior.find(x=>x.module===row.module);ck("exact native prior source/object "+row.module,pin(row.source,old?.source)&&pin(row.object,old?.object));bytes+=row.object.bytes;}
 ck("native prior object bytes",bytes===46252208);
 ck("external original scopes remain copy-only",c.root361_objects_copied===21&&b.root361_objects_copied===21&&c.root361_new_full_public_type_audits===0&&b.root361_new_full_public_type_audits===0);
 ck("external expected inventory exact",p.externalExpected.length===21&&c.root361_restored_rows.length===21);
 let externalBytes=0;for(const row of c.root361_restored_rows){const old=p.externalExpected.find(x=>x.module===row.module);ck("exact external original source/object "+row.module,pin(row.source,old?.source)&&pin(row.object,old?.object)&&row.origin.full_public_type_audits_granted===0&&row.origin.no_compile===true&&row.origin.no_replay===true);ck("original external object retained in current stream "+row.module,files.some(x=>pin(x.pin,row.object)));externalBytes+=row.object.bytes;}
 ck("external original object bytes",externalBytes===8934672);
 ck("combined copy inventory exact",eq(c.restored_rows,[...c.native_restored_rows,...c.root361_restored_rows])&&eq(b.restored_original_cache,c.restored_rows)&&eq(b.root361_restored_original_cache,c.root361_restored_rows)&&bytes+externalBytes===55186880);
 ck("combined original module uniqueness",new Set(c.restored_rows.map(x=>x.module)).size===83);
 ck("Return prior audit copied once",b.prior_same_object_qualification_copied===1&&c.prior_same_object_qualification_copied===1);
 ck("no Return type reentry",!files.some(x=>x.path==="quarantined_restart_public_types/AUDIT_ENTRY.json"));
 const passed=[],failed=[],held=[];let sourceAudits=0,types=0;
 for(const r of b.results){
  const spec=s.build_order.find(x=>x.index===r.index),base="source_"+r.index+"/";
  const raw=j(base+"RECEIPT.json"),qr=j(base+"QUALIFIED_RECEIPT.json"),out=by.get(base+"STDOUT.txt"),err=by.get(base+"STDERR.txt");
  ck("selected full source "+r.module,r.module===spec.module&&pin(r.source,spec.source)&&pin(by.get(base+"SOURCE.lean.txt").pin,spec.source));
  ck("source receipts "+r.module,eq(raw,r.original)&&eq(qr,r));
  ck("one original source entry "+r.module,by.has(base+"SOURCE_CONSUMED.json")&&by.has(base+"PROCESS_STARTED.json")&&raw.original_invocations===1);
  ck("source stdout/stderr "+r.module,raw.stdout.bytes===out.pin.bytes&&raw.stdout.sha256===out.pin.sha256&&raw.stderr.bytes===err.pin.bytes&&raw.stderr.sha256===err.pin.sha256);
  if(raw.status==="PASS"){
   const sa=audit(out.content);
   ck("source kernel PASS "+r.module,raw.exit_code===0&&raw.adoptable_object===true&&!/error:|sorryAx/.test(out.content));
   ck("exact clean source audits "+r.module,sa.length===spec.audits.length&&eq(sa.map(x=>x.declaration),spec.audits)&&clean(sa));
   ck("fresh original object retained "+r.module,files.some(x=>pin(x.pin,raw.candidate_object)));
   sourceAudits+=sa.length;
   const t=r.imported_type_audit,ab="source_"+r.index+"_public_types/",desc=spec.public_type_audit;
   ck("current exact driver "+r.module,!!t&&pin(t.source,desc.source)&&pin(by.get(ab+"AUDIT.lean.txt")?.pin,desc.source)&&pin(j(ab+"AUDIT_ENTRY.json").source,desc.source));
   ck("literal driver receipt "+r.module,eq(j(ab+"RECEIPT.json"),t)&&b.imported_type_audit_results.some(x=>eq(x,t)));
   ck("no provider/proof calls in type audit "+r.module,t.original_subject_proof_recompilations===0&&t.accepted_provider_source_invocations===0);
   if(t.status==="PASS"){
    const ta=audit(by.get(ab+"STDOUT.txt").content);
    ck("full exact imported types "+r.module,t.exit_code===0&&t.public_type_count===spec.public_type_count&&eq(ta,t.printed_axioms)&&eq(ta.map(x=>x.declaration),desc.audits)&&clean(ta)&&by.has(ab+"Audit.olean"));
    ck("clean pinned type output "+r.module,pin(by.get(ab+"STDOUT.txt").pin,t.stdout)&&pin(by.get(ab+"STDERR.txt").pin,t.stderr)&&!/error:|sorryAx/.test(by.get(ab+"STDOUT.txt").content));
    ck("source adopted after both passes "+r.module,r.status==="PASS"&&r.usable_fresh_object===true);
    const fresh=c.verified_new_guard_objects.find(x=>x.module===r.module)?.fresh;
    ck("exact new cache object "+r.module,pin(fresh?.source,r.source)&&pin(fresh?.object,raw.candidate_object));
    types+=t.public_type_count;passed.push(r);
   }else{
    ck("failed type held outside pool "+r.module,r.status==="IMPORT_TYPE_AUDIT_REJECTED"&&r.usable_fresh_object===false&&!c.verified_new_guard_objects.some(x=>x.module===r.module));
    held.push(r);
   }
  }else{
   ck("source rejected outside pool "+r.module,raw.exit_code!==0&&raw.adoptable_object===false&&r.usable_fresh_object===false&&!c.verified_new_guard_objects.some(x=>x.module===r.module));
   ck("failed source has no type entry "+r.module,!by.has("source_"+r.index+"_public_types/AUDIT_ENTRY.json"));
   failed.push(r);
  }
 }
 for(const u of b.uninvoked){const spec=s.build_order.find(x=>x.index===u.index);ck("explicit uninvoked "+u.module,u.status==="EXPLICIT_UNINVOKED"&&u.compiler_invocations===0&&pin(u.source,spec.source)&&u.module===spec.module&&!by.has("source_"+u.index+"/SOURCE_CONSUMED.json")&&!by.has("source_"+u.index+"/PROCESS_STARTED.json"));}
 ck("new cache exactly accepted",c.verified_new_guard_objects.length===passed.length);
 const dependency=passed.some(x=>x.index===1);if(!dependency)ck("dependent StockPump never entered without qualified StockCut",b.uninvoked.some(x=>x.index===4)&&!by.has("source_4/SOURCE_CONSUMED.json")&&!by.has("source_4/PROCESS_STARTED.json"));
 ck("terminal conclusion matches actual cohort",m.conclusion===(passed.length===5?"success":"failure"));
 ck("all original stream paths distinct",by.size===files.length);
 return{schema:"P196_ROOT_GUARD18_NATIVE_REVIEW_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,accepted:passed.map(x=>x.module),source_failed:failed.map(x=>x.module),type_held:held.map(x=>x.module),uninvoked:b.uninvoked.map(x=>x.module),source_invocations:b.results.length,type_invocations:b.imported_type_audit_results.length,accepted_public_types:types,clean_source_audits:sourceAudits,provider_replay:0,original_source_replay:0};
}
