function checkProfile30Closure(I,H){
 const checks=[];const ck=(label,ok)=>checks.push({label,ok:!!ok});const eq=(label,a,b)=>ck(label,H.equal(a,b));const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const C=JSON.parse(I.closure.raw),P=JSON.parse(I.providers.raw),A=JSON.parse(I.prior_api.raw),R=JSON.parse(I.adoption.raw),K=JSON.parse(I.contracts.raw);
 eq("closure physical pin",H.textPin(I.closure.raw),pin(I.closure.pin));eq("provider table physical pin",H.textPin(I.providers.raw),pin(I.providers.pin));eq("adoption physical pin",H.textPin(I.adoption.raw),pin(I.adoption.pin));
 eq("prior full closure bound",C.prior_complete_closure,A.current_closure);eq("same supplier contract packet",C.inherited_complete_supplier_contracts,pin(I.contracts.pin));eq("exact existing provider table",C.current_exact_47_provider_table,pin(I.providers.pin));
 eq("module count",C.modules.length,33);eq("unique modules",new Set(C.modules.map(x=>x.module)).size,33);eq("32 qualified plus own",C.counts,{providers:32,own:1,modules:33,pending_providers:0,new_type_or_theorem_credit:0});
 const own=C.modules.find(x=>x.module===C.module);eq("own source",own.source,pin(I.source.pin));eq("own unchanged driver",own.driver,pin(I.driver.pin));eq("own uncompiled",own.status,"FRESH_MEASURED_GUARD29_REPAIR_UNCOMPILED");eq("own no object",own.object,null);
 const imports=[...I.source.raw.matchAll(/^import (.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));eq("own exact imports",own.imports,imports);
 const fields=["module","source","object","imports","kind","transport_kind"];
 for(const r of C.modules.filter(x=>x!==own)){
   const t=P.providers.find(x=>x.module===r.module),o=P.owners.find(x=>x.module===r.module);
   eq("exact saved provider "+r.module,Object.fromEntries(fields.map(k=>[k,r[k]])),Object.fromEntries(fields.map(k=>[k,t?.[k]])));
   eq("exact authority row "+r.module,r.qualification,o);
   eq("zero new credit "+r.module,r.qualification.new_full_type_credit,0);
 }
 const index=new Map(C.modules.map(x=>[x.module,x])),vis=new Set(),stack=new Set();let cycle=false,missing=[];
 function visit(n){if(n==="Std")return;if(stack.has(n)){cycle=true;return;}if(vis.has(n))return;const r=index.get(n);if(!r){missing.push(n);return;}stack.add(n);for(const x of r.imports)visit(x);stack.delete(n);vis.add(n);}
 visit(C.module);eq("no missing import",missing,[]);eq("no cycle",cycle,false);eq("reachable exact cone",vis.size,33);
 eq("old source consumed",C.old_source_consumption.source,pin(I.before_source.pin));eq("old stdout",C.old_source_consumption.stdout,pin(I.stdout.pin));eq("old receipt",C.old_source_consumption.receipt,pin(I.receipt.pin));eq("old rejection",C.old_source_consumption.status,"WHOLE_SOURCE_REJECTED_NO_IMPORTED_TYPE_ENTRY");
 const rk=K.contracts.find(x=>x.name==="rank_eq_getD"),owner=index.get(rk.owner_module);
 eq("rank supplier actual source",owner.source,rk.owner_identity);eq("rank supplier native qualification",owner.kind,"ORIGINAL_GUARD27_SOURCE_AND_TYPES_PASS");
 eq("actual29 zero-admission status",R.status,"VERIFIED_ORIGINAL_PARTITION_ZERO_NEW_ADMISSIONS");eq("no new source admissions",R.source_and_type_admissions,[]);
 eq("same original native pool count",R.original_pool_unchanged,42);eq("same affine provider count",R.separate_affine_providers_unchanged,5);eq("same total provider count",R.provider_count_after_admission,47);eq("one rejected source",R.rejected_sources.length,1);eq("rejected source identity",R.rejected_sources[0].source,pin(I.before_source.pin));eq("rejected receipt authority",R.rejected_sources[0].evidence.source_receipt,pin(I.receipt.pin));eq("thirteen explicitly uninvoked",R.uninvoked.length,13);eq("zero provider recompilations",R.provider_recompilations,0);eq("zero new archive acquisitions",R.new_external_archive_acquisitions,0);
 return {schema:"P196_PROFILE_SUCCESSOR_GUARD30_PEER_CLOSURE_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.ok),checks,limits:"Existing authority rows and prior closed supplier review reused; no source/provider/driver execution or original endpoint access."};
}
