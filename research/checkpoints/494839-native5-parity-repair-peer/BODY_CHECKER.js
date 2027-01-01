function reviewNative5ParityCore(D,H){
 const records=[],eq=(name,a,b)=>records.push({name,pass:H.equal(a,b)}),ok=(name,v)=>eq(name,!!v,true);
 for(const[k,v]of Object.entries(D))eq("whole pin "+k,H.textPin(v.raw),v.pin);
 const old=D.oldSource.raw,cur=D.source.raw,inv=JSON.parse(D.inverse.raw),api=JSON.parse(D.oldAPI.raw),r=JSON.parse(D.receipt.raw),q=JSON.parse(D.qualified.raw);
 eq("prior source",inv.prior_source,D.oldSource.pin);eq("new source",inv.source,D.source.pin);eq("unchanged driver",inv.unchanged_driver,D.driver.pin);
 eq("full before",inv.full_before_utf8,old);eq("full after",inv.full_after_utf8,cur);
 eq("one source region",inv.regions.length,1);eq("one reverse region",inv.inverse_regions.length,1);
 let f=old;for(const e of inv.regions){eq("forward slice",f.slice(e.start_utf16,e.start_utf16+e.delete_utf8.length),e.delete_utf8);f=f.slice(0,e.start_utf16)+e.insert_utf8+f.slice(e.start_utf16+e.delete_utf8.length);}eq("whole forward",f,cur);
 for(const e of inv.inverse_regions){eq("reverse slice",f.slice(e.start_utf16,e.start_utf16+e.delete_utf8.length),e.delete_utf8);f=f.slice(0,e.start_utf16)+e.insert_utf8+f.slice(e.start_utf16+e.delete_utf8.length);}eq("whole reverse",f,old);
 const e=inv.regions[0],changed="supplied_periodic_mass_midpoint";
 eq("all nine defining declarations",api.own_declarations.length,9);
 for(const d of api.own_declarations){
  eq("prior full declaration "+d.name,old.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  eq("unchanged complete header "+d.name,cur.split(d.full_header).length,2);
  const body=d.name===changed?d.full_declaration.replace(e.delete_utf8,e.insert_utf8):d.full_declaration;
  eq("exact current body "+d.name,cur.split(body).length,2);
 }
 eq("exact unchanged imports",[...cur.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[...old.matchAll(/^import (.+)$/gm)].map(m=>m[1]));
 eq("driver current parent pin",api.subject.driver,D.driver.pin);
 eq("two complete types",api.public_types.length,2);
 for(const t of api.public_types)eq("literal complete imported example "+t.name,D.driver.raw.split(t.full_example).length,2);
 eq("source ordered audits",[...cur.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[...old.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]));
 eq("driver ordered audits",[...D.driver.raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),api.ordered_audits);
 const want="    have h1 : actualStock q L c n p i =\n        actualStock q L c n 0 i+(1 : Int)*cycleStockShift c p i := by\n      simpa only [Nat.mul_one,Nat.zero_add] using hTail.2.2 0 1 i\n    have h2 : actualStock q L c n (p*2) i =\n        actualStock q L c n 0 i+(2 : Int)*cycleStockShift c p i := by\n      simpa only [Nat.zero_add] using hTail.2.2 0 2 i\n    unfold actualStock at h1 h2\n    rw [hReturn] at h1\n    rw [hPhase2] at h2\n    simp only [iterate,Nat.add_zero] at h1 h2";
 eq("exact explicitly typed-index correction",e.insert_utf8,want);
 ok("typed first identity before unfolding",cur.indexOf("have h1 : actualStock q L c n p i")<cur.indexOf("unfold actualStock at h1 h2"));
 ok("typed second identity before unfolding",cur.indexOf("have h2 : actualStock q L c n (p*2) i")<cur.indexOf("unfold actualStock at h1 h2"));
 eq("original diagnostic pin",inv.original_diagnostic,D.stdout.pin);eq("original source receipt",inv.source_receipt.git_blob,D.receipt.pin.git_blob);eq("original qualified rejection",inv.qualified_rejection.git_blob,D.qualified.pin.git_blob);
 eq("original receipt source",r.source,D.oldSource.pin);eq("qualified exact original receipt",q.original,r);eq("old source rejected",r.status,"REJECTED");eq("no rejected object usable",q.usable_fresh_object,false);
 eq("diagnostic exact bytes",r.stdout.bytes,D.stdout.pin.bytes);eq("diagnostic exact SHA",r.stdout.sha256,D.stdout.pin.sha256);
 ok("diagnostic retains measured hidden index",D.stdout.raw.includes("iterate profileSuccessor (0 + p * 1) c"));
 return {schema:"P196_NATIVE5_PARITY_INDEPENDENT_CORE_CHECKS_V1",comparisons:records.length,findings:records.filter(r=>!r.pass),records,execution:{native:0,Lean:0,source:0,driver:0,provider:0,observer:0,original_endpoints:0,refs:0}};
}
