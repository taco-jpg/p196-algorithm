function checkBoundedMeasuredRepairDistinct(I,H,parse){
 const checks=[];const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(n,a,b)=>checks.push({name:n,pass:JSON.stringify(stable(a))===JSON.stringify(stable(b))});
 const ok=(n,b)=>checks.push({name:n,pass:!!b});
 const old=I.old.subject.source_text,cur=I.api.subject.source_text,inv=I.inverse;
 eq("Old source identity",H.textPin(old),inv.old_source);eq("Current source identity",H.textPin(cur),inv.new_source);
 eq("Inverse exact old whole text",inv.before_text,old);eq("Inverse exact new whole text",inv.after_text,cur);
 let f=old,b=cur;for(const r of [...inv.regions].reverse()){
  eq(r.declaration+" old region",old.slice(r.old_start_utf16,r.old_end_utf16),r.before);
  eq(r.declaration+" new region",cur.slice(r.new_start_utf16,r.new_end_utf16),r.after);
  f=f.slice(0,r.old_start_utf16)+r.after+f.slice(r.old_end_utf16);
  b=b.slice(0,r.new_start_utf16)+r.before+b.slice(r.new_end_utf16);
 }
 eq("Whole forward inverse",f,cur);eq("Whole reverse inverse",b,old);
 eq("Exactly measured private helpers",inv.regions.map(x=>x.declaration),["window_split","window_constant"]);
 const ds=parse(cur,I.api.subject.module,H).map(d=>{const whole=d.full_declaration.replace(/\n\/-[^]*?-\/\s*$/,"").trimEnd();return whole===d.full_declaration?d:{...d,full_declaration:whole,source_end_utf16:d.source_start_utf16+whole.length,declaration_identity:H.textPin(whole)};});eq("Independently parsed complete declarations",ds,I.api.declarations);
 ok("All13 declarations retained",ds.length===13);
 for(let i=0;i<ds.length;i++){const x=ds[i],y=I.old.declarations[i];eq(x.name+" unchanged header",x.full_header,y.full_header);eq(x.name+" unchanged type",x.full_type,y.full_type);if(!["window_split","window_constant"].includes(x.name))eq(x.name+" unchanged body",x.full_declaration,y.full_declaration);}
 eq("All11 complete public types unchanged",I.api.public_types,I.old.public_types);
 eq("All6 source audits unchanged",I.api.ordered_audits,I.old.ordered_audits);
 eq("Exact full imported driver unchanged",I.api.driver,I.old.driver);
 eq("Original rejected source",I.batch.results[2].source,inv.old_source);
 ok("Original whole rejection remains",I.batch.results[2].status==="REJECTED"&&I.batch.results[2].usable_fresh_object===false);
 eq("Original measured stdout identity",H.textPin(I.stdout),inv.measured_original_stdout);
 ok("Two actual index errors retained",(I.stdout.match(/: error:/g)||[]).length===2&&I.stdout.includes("Fin (2 * (x + y) / 2)")&&I.stdout.includes("Fin (2 * n / 2)")&&I.stdout.includes("sorryAx"));
 ok("Half-width normalization before window expansion",cur.includes("rw [hdiv, htail] at h\n  simpa only [inputWindow")&&cur.includes("rw [hdiv] at h\n  simpa only [inputWindow"));
 ok("No proof bypass",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(cur));
 eq("All22 original provider sources retained",I.authority.providers.map(p=>p.module),I.base.order);
 for(const p of I.authority.providers){
  const node=I.base.nodes.find(n=>n.module===p.module),prior=I.cache.native_restored_rows.find(n=>n.module===p.module),fresh=I.adoption.accepted.find(n=>n.module===p.module);
  eq("Whole source "+p.module,H.textPin(node.source_text),p.source);
  const owner=prior||fresh;ok("Actual accepted owner "+p.module,!!owner);
  if(owner){eq("Exact accepted source "+p.module,owner.source,p.source);eq("Exact accepted object "+p.module,owner.object,p.object);}
  ok("No new provider execution "+p.module,p.fresh_compilation_in_this_work===false);
 }
 eq("Closure current authority",I.closure.provider_rows,I.authority.providers);
 eq("Full closure order",I.closure.order,[...I.base.order,I.api.subject.module]);
 eq("Closure exact source",I.closure.own.source,I.api.subject.source);
 eq("Closure whole source text",I.closure.own.source_text,cur);
 eq("Complete closure has no missing imports",I.closure.missing_imports,[]);
 ok("Exactly33 full direct contracts",I.contracts.contracts.length===33);
 for(const c of I.contracts.contracts){
  const n=I.base.nodes.find(n=>n.module===c.module),p=I.authority.providers.find(p=>p.module===c.module);
  eq("Contract whole slice "+c.qualified_name,n.source_text.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  eq("Contract source "+c.qualified_name,c.source,n.source);
  eq("Contract native object "+c.qualified_name,c.current_provider_object,p.object);
  eq("Contract whole hash "+c.qualified_name,H.textPin(c.full_declaration),c.declaration_identity);
 }
 eq("Official SDK contract identities unchanged",I.api.official_sdk_contracts,I.old.official_sdk_contracts);
 ok("Fresh own source remains uncompiled",I.api.counts.own_uncompiled===1&&I.api.execution.native===false&&I.api.execution.compiler===false);
 return {schema:"P196_BOUNDED_STOCK_GUARD20_REPAIR_DISTINCT_CHECKS_V1",status:checks.every(x=>x.pass)?"SOURCE_PEER_PASS_NATIVE_PENDING":"FINDINGS",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,native_execution:0};
}