function verifyGuard13(input,H) {
 const {batch,cache,previous,selection,manifest,metadata,files,activation,manifestPin,selectionPin}=input;
 const checks=[],byPath=new Map(files.map(f=>[f.path,f]));
 const canonical=x=>Array.isArray(x)?x.map(canonical):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x);
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const pin=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const check=(name,ok)=>checks.push({name,pass:!!ok});
 const audit=s=>{const out=[];for(const m of s.matchAll(/'([^']+)' (does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])/g))out.push({declaration:m[1],axioms:m[2].startsWith("does not")?[]:m[3].split(",").map(x=>x.trim()).filter(Boolean)});return out;};
 check("terminal original identity",metadata.id===52983174426&&metadata.run_attempt===1&&metadata.run_number===1&&metadata.head_sha===activation&&metadata.status==="completed");
 check("terminal mixed outcome failure",metadata.conclusion==="failure");
 check("batch original run/head",batch.run_id===52983174426&&batch.attempt===1&&batch.head===activation);
 check("exact manifest",pin(batch.manifest,manifestPin));
 check("exact selection",pin(batch.selection,selectionPin));
 check("three source entries",batch.source_compiler_invocations===3&&batch.new_guard_source_compiler_invocations===3&&batch.results.length===3);
 check("two actual type entries",batch.imported_type_audit_compiler_invocations===2&&batch.imported_type_audit_results.length===2);
 for(const k of ["dependency_cache_compiler_invocations","restored_provider_compiler_invocations","prior_passed_type_audit_reexecutions","quarantined_original_proof_recompilations","quarantined_imported_type_audit_compiler_invocations","historical_objects_copied","historical_registry_or_ledger_writes"])check("zero "+k,batch[k]===0);
 check("no automatic retry",batch.automatic_retry_allowed===false);
 const prior=[...previous.restored_rows,...previous.verified_new_guard_objects.map(x=>({module:x.module,...x.fresh}))];
 check("43 providers copied",cache.restored_rows.length===43);
 for(const r of cache.restored_rows){const p=prior.find(x=>x.module===r.module);check("copied exact "+r.module,pin(r.source,p?.source)&&pin(r.object,p?.object));}
 for(const r of batch.results){
  const s=selection.build_order.find(x=>x.index===r.index),base="source_"+r.index+"/";
  check("selected source full record "+r.module,eq(r.source,s.source));
  check("source raw identity "+r.module,pin(byPath.get(base+"SOURCE.lean.txt")?.pin,s.source));
  check("original receipt whole "+r.module,eq(JSON.parse(byPath.get(base+"RECEIPT.json").content),r.original));
  check("qualified receipt whole "+r.module,eq(JSON.parse(byPath.get(base+"QUALIFIED_RECEIPT.json").content),r));
  check("original entered once "+r.module,r.original.original_invocations===1&&r.original.new_guard_source_compiler_invocations===1&&r.original.dependency_cache_compiler_invocations===0);
  for(const [key,file] of [["stdout","STDOUT.txt"],["stderr","STDERR.txt"]]){const p=byPath.get(base+file).pin;check("raw "+key+" "+r.module,p.bytes===r.original[key].bytes&&p.sha256===r.original[key].sha256);}
  if(r.status==="PASS"){
   const p=cache.verified_new_guard_objects.find(x=>x.module===r.module),o=byPath.get(base+r.module.split(".").pop()+".olean");
   check("adoptable original "+r.module,r.original.status==="PASS"&&r.original.exit_code===0&&r.original.adoptable_object===true&&r.usable_fresh_object===true);
   check("object original and fresh "+r.module,pin(o.pin,r.original.candidate_object)&&pin(o.pin,p?.fresh.object));
   check("fresh source literal record "+r.module,eq(p.fresh.source,s.source)&&p.fresh.origin==="ORIGINAL_GUARD13_SOURCE_BUILD");
   const out=byPath.get(base+"STDOUT.txt").content,axes=audit(out);
   check("actual source audit order "+r.module,eq(axes.map(x=>x.declaration),s.audits));
   check("actual source audit receipt "+r.module,eq(axes,r.original.printed_axioms));
   check("only allowed source axioms "+r.module,axes.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)))&&!/\berror:|sorryAx/.test(out));
   const t=r.imported_type_audit,tp="source_"+r.index+"_public_types/";
   check("type status and count "+r.module,t.status==="PASS"&&t.exit_code===0&&t.public_type_count===s.public_type_count);
   check("type driver source "+r.module,pin(t.source,s.public_type_audit.source)&&pin(t.source,byPath.get(tp+"AUDIT.lean.txt").pin));
   check("type receipt whole "+r.module,eq(JSON.parse(byPath.get(tp+"RECEIPT.json").content),t));
   check("type no proof/provider replay "+r.module,t.original_subject_proof_recompilations===0&&t.accepted_provider_source_invocations===0);
   for(const [key,file]of[["stdout","STDOUT.txt"],["stderr","STDERR.txt"]])check("type raw "+key+" "+r.module,pin(t[key],byPath.get(tp+file).pin));
   const ta=audit(byPath.get(tp+"STDOUT.txt").content);
   check("type actual audit order "+r.module,eq(ta.map(x=>x.declaration),s.audits));
   check("type actual audit receipt "+r.module,eq(ta,t.printed_axioms));
   check("only allowed type axioms "+r.module,ta.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)))&&!/\berror:|sorryAx/.test(byPath.get(tp+"STDOUT.txt").content));
  }else{
   check("failed monitor exact status",r.index===0&&r.status==="REJECTED"&&r.original.exit_code===1&&r.original.adoptable_object===false&&r.usable_fresh_object===false);
   check("failed monitor not adopted",!cache.verified_new_guard_objects.some(x=>x.module===r.module));
   check("three preserved monitor diagnostics",(byPath.get(base+"STDOUT.txt").content.match(/: error:/g)||[]).length===3);
  }
 }
 check("two unchanged dependents explicitly uninvoked",batch.uninvoked.length===2&&batch.uninvoked.every(x=>[1,2].includes(x.index)&&x.compiler_invocations===0&&x.status==="EXPLICIT_UNINVOKED"&&eq(x.source,selection.build_order[x.index].source)));
 check("two accepted cache objects",cache.verified_new_guard_objects.length===2);
 check("35 new public types",batch.imported_type_audit_results.reduce((n,x)=>n+x.public_type_count,0)===35);
 check("26 new source audits",batch.results.filter(x=>x.status==="PASS").reduce((n,x)=>n+x.original.printed_axioms.length,0)===26);
 check("610 original raw files",files.length===610&&new Set(files.map(x=>x.path)).size===610);
 return {schema:"P196_ROOT494839_GUARD13_NATIVE_REVIEW_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,accepted_modules:batch.results.filter(x=>x.status==="PASS").map(x=>x.module),failed_modules:batch.results.filter(x=>x.status!=="PASS").map(x=>x.module),uninvoked_modules:batch.uninvoked.map(x=>x.module),source_invocations:3,imported_type_invocations:2,provider_replay:0,prior_type_replay:0};
}
