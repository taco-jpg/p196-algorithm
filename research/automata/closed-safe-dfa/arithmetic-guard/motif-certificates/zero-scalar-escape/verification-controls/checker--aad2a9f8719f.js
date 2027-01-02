const checkLocatorRepair = function checkLocatorRepair(D,H) {
 const checks=[];const test=(label,ok)=>checks.push({label,ok:!!ok});
 const P=D.authority.providers;
 const old={},cur={};
 for(const tag of ["CLOSURE","CONTRACTS","API"]){
   old[tag]=JSON.parse(D.before[tag].raw);cur[tag]=JSON.parse(D.after[tag].raw);
   test(tag+" full old text identity",H.equal(H.textPin(D.before[tag].raw),D.before[tag].pin));
   test(tag+" full current text identity",H.equal(H.textPin(D.after[tag].raw),D.after[tag].pin));
 }
 const resolve=(root,path)=>path.reduce((x,k)=>x?.[k],root);
 const counts={CLOSURE:0,CONTRACTS:0};
 for(const tag of ["CLOSURE","CONTRACTS"]){
   const rows=tag==="CLOSURE"?cur[tag].nodes:cur[tag].whole_sources;
   for(const [i,row] of rows.entries()){
     const q=tag==="CLOSURE"?row.qualification:row.current_qualification;if(!q)continue;
     const j=P.findIndex(p=>p.module===row.module);counts[tag]++;
     test(tag+" "+row.module+" unique module",P.filter(p=>p.module===row.module).length===1);
     test(tag+" "+row.module+" nonnegative exact locator",j>=0&&H.equal(q.path,["providers",j]));
     test(tag+" "+row.module+" exact authority",H.equal(q.authority,D.authority_pin));
     const actual=resolve(D.authority,q.path);
     test(tag+" "+row.module+" dereferenced module",actual?.module===row.module);
     test(tag+" "+row.module+" dereferenced source",H.equal(actual?.source,row.source));
     test(tag+" "+row.module+" complete provider scope",H.equal(actual,q.complete_original_scope));
     if(row.object)test(tag+" "+row.module+" dereferenced object",H.equal(actual?.object,row.object));
     const before=tag==="CLOSURE"?old[tag].nodes[i]:old[tag].whole_sources[i];
     const clone=JSON.parse(JSON.stringify(row));(tag==="CLOSURE"?clone.qualification:clone.current_qualification).path=["providers",-1];
     test(tag+" "+row.module+" no other row changes",H.equal(clone,before));
   }
 }
 test("exactly 16 closure locators",counts.CLOSURE===16);
 test("exactly seven whole-supplier locators",counts.CONTRACTS===7);
 for(const tag of ["CLOSURE","CONTRACTS"]){
   const reverted=JSON.parse(JSON.stringify(cur[tag]));
   const rows=tag==="CLOSURE"?reverted.nodes:reverted.whole_sources;
   for(const row of rows){const q=tag==="CLOSURE"?row.qualification:row.current_qualification;if(q)q.path=["providers",-1];}
   test(tag+" complete inverse reconstructs old object",H.equal(reverted,old[tag]));
   test(tag+" complete inverse reconstructs old text",JSON.stringify(reverted,null,2)+"\n"===D.before[tag].raw);
 }
 test("API current closure pin",H.equal(cur.API.dependency_closure.document,D.after.CLOSURE.pin));
 test("API current contract pin",H.equal(cur.API.used_defining_contracts.document,D.after.CONTRACTS.pin));
 const revertAPI=JSON.parse(JSON.stringify(cur.API));revertAPI.dependency_closure.document=D.before.CLOSURE.pin;revertAPI.used_defining_contracts.document=D.before.CONTRACTS.pin;
 test("complete API inverse reconstructs old object",H.equal(revertAPI,old.API));
 test("complete API inverse reconstructs old text",JSON.stringify(revertAPI,null,2)+"\n"===D.before.API.raw);
 test("API source unchanged",H.equal(cur.API.subject.source,D.source.pin));
 test("API driver unchanged",H.equal(cur.API.subject.driver,D.driver.pin));
 test("API complete source unchanged",cur.API.subject.full_source_utf8===D.source.raw);
 test("API complete imported driver unchanged",cur.API.subject.full_driver_utf8===D.driver.raw);
 for(const parent of cur.API.parents){
   const q=parent.current_qualification,actual=resolve(D.authority,q.path);
   test("API parent exact authoritative module",actual?.module===parent.module);
   test("API parent exact source",H.equal(actual?.source,parent.source));
   test("API parent exact object",H.equal(actual?.object,parent.object));
 }
 for(const [tag,object]of Object.entries(cur)){
   let invalid=0;const walk=(x)=>{if(x&&typeof x==="object"){if(Array.isArray(x)&&x[0]==="providers"&&(!Number.isInteger(x[1])||x[1]<0||x[1]>=P.length))invalid++;for(const y of Object.values(x))walk(y);}};walk(object);
   test(tag+" all recursive provider locators valid",invalid===0);
 }
 test("all 23 inverse changes have exact module indices",D.inverse.locator_changes.length===23&&D.inverse.locator_changes.every(c=>H.equal(c.after,["providers",P.findIndex(p=>p.module===c.module)])));
 for(const doc of D.inverse.documents){test("inverse retains "+doc.name+" full before text",doc.before.full_utf8===D.before[doc.name].raw);test("inverse retains "+doc.name+" full after text",doc.after.full_utf8===D.after[doc.name].raw);}
 return {schema:"P196_ZERO_SCALAR_ESCAPE_LOCATOR_CORRECTION_CHECKS_V1",checks,comparisons:checks.length,findings:checks.filter(c=>!c.ok),source_driver_changes:0,native_invocations:0};
};
