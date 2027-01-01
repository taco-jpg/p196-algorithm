function checkSquareCycleCorrection(I,H) {
 const checks=[], ck=(name,ok)=>checks.push({name,ok:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const at=(o,p)=>p.reduce((v,k)=>v[k],o);
 function reconstruct(doc, inv, forward) {
   let out=JSON.parse(JSON.stringify(doc));
   const changes=forward?inv.changes:inv.changes.slice().reverse();
   for(const c of changes){
     const p=c.path.slice(0,-1), key=c.path[c.path.length-1], parent=at(out,p);
     const oldSide=forward?"before":"after", newSide=forward?"after":"before";
     ck("inverse leaf "+(forward?"forward ":"reverse ")+c.path.join("."),Object.hasOwn(parent,key)===c[oldSide+"_exists"] && (!c[oldSide+"_exists"] || eq(parent[key],c[oldSide])));
     if(c[newSide+"_exists"])parent[key]=JSON.parse(JSON.stringify(c[newSide]));else delete parent[key];
   }
   for(const order of inv.object_orders){
     const keys=order[forward?"after":"before"], prior=at(out,order.path);
     ck("inverse key set "+(forward?"forward ":"reverse ")+order.path.join("."),keys.length===Object.keys(prior).length&&keys.every(k=>Object.hasOwn(prior,k)));
     const ordered={};for(const k of keys)ordered[k]=prior[k];
     if(!order.path.length)out=ordered;else at(out,order.path.slice(0,-1))[order.path.at(-1)]=ordered;
   }
   return JSON.stringify(out,null,2)+"\n";
 }
 for(const name of ["SDK","API"]){
   const d=I[name], inv=d.inverse;
   ck(name+" before exact",pinEq(H.textPin(d.before_raw),inv.before));
   ck(name+" after exact",pinEq(H.textPin(d.after_raw),inv.after));
   ck(name+" whole forward reconstruction",reconstruct(JSON.parse(d.before_raw),inv,true)===d.after_raw);
   ck(name+" whole reverse reconstruction",reconstruct(JSON.parse(d.after_raw),inv,false)===d.before_raw);
 }
 const old=JSON.parse(I.SDK.before_raw), cur=JSON.parse(I.SDK.after_raw);
 ck("only 30 expected SDK scalar changes",I.SDK.inverse.changes.length===30&&I.SDK.inverse.changes.every(c=>c.path[0]==="contracts"&&[2,3,11].includes(c.path[1])));
 ck("whole SDK source texts literal",eq(old.whole_sources,cur.whole_sources));
 ck("default import route literal",eq(old.default_import_route,cur.default_import_route));
 const prefixes={2:"@[simp] ",3:"@[simp] ",11:"@[pp_using_anonymous_constructor]\n"};
 for(let i=0;i<cur.contracts.length;i++){
   const a=old.contracts[i],b=cur.contracts[i];
   if(!Object.hasOwn(prefixes,i)){ck("SDK unchanged row "+i,eq(a,b));continue;}
   const prefix=prefixes[i], whole=cur.whole_sources.find(w=>w.module===b.module);
   ck(b.qualified_name+" exact leading attribute",b.full_header===prefix+a.full_header&&b.full_declaration===prefix+a.full_declaration);
   ck(b.qualified_name+" exact source extent",whole&&whole.full_source_utf8.slice(b.source_start_utf16,b.source_end_utf16)===b.full_declaration);
   ck(b.qualified_name+" UTF16 start",b.source_start_utf16===a.source_start_utf16-prefix.length);
   ck(b.qualified_name+" byte start",b.source_start_byte===H.textPin(whole.full_source_utf8.slice(0,b.source_start_utf16)).bytes);
   ck(b.qualified_name+" byte end",b.source_end_byte===H.textPin(whole.full_source_utf8.slice(0,b.source_end_utf16)).bytes);
   ck(b.qualified_name+" header hash",pinEq(H.textPin(b.full_header),b.header_identity));
   ck(b.qualified_name+" full declaration hash",pinEq(H.textPin(b.full_declaration),b.declaration_identity));
 }
 const a=JSON.parse(I.API.before_raw),b=JSON.parse(I.API.after_raw);
 ck("API exactly four allowed changes",I.API.inverse.changes.length===4&&I.API.inverse.changes.every(c=>c.path[0]==="standard_library_contracts"||c.path[0]==="standard_library_contract_correction"));
 for(const k of Object.keys(a))if(k!=="standard_library_contracts")ck("API unchanged "+k,eq(a[k],b[k]));
 ck("API current SDK pin",pinEq(b.standard_library_contracts.document,H.textPin(I.SDK.after_raw)));
 ck("API retained finding",pinEq(b.standard_library_contract_correction.finding,I.finding));
 ck("API retained history",pinEq(b.standard_library_contract_correction.prior_API,H.textPin(I.API.before_raw)));
 return {schema:"P196_SQUARE_CYCLE_METADATA_CORRECTION_PEER_CHECKS_V1",status:checks.every(x=>x.ok)?"PASS":"FAIL",checks,counts:{comparisons:checks.length,passed:checks.filter(x=>x.ok).length,findings:checks.filter(x=>!x.ok).length},execution:{source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,ref_mutations:0}};
}