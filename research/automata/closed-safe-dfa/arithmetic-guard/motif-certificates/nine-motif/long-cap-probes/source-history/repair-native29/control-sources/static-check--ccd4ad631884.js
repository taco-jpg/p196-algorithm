function check(I,H){
 const R=[],F=[];const ck=(n,a,b)=>{const ok=H.equal(a,b);R.push({label:n,ok});if(!ok)F.push({label:n,actual:a,expected:b});},pin=(n,s,p)=>ck(n,H.textPin(s),p);
 const O=I.old,N=I.current,P=I.authority.object.providers;
 const os=O.SOURCE.raw,ns=N.SOURCE.raw,od=JSON.parse(O.DECLARATIONS.raw),nd=JSON.parse(N.DECLARATIONS.raw),ot=JSON.parse(O.TYPES.raw),nt=JSON.parse(N.TYPES.raw),iv=JSON.parse(N.SOURCE_INVERSE.raw);
 for(const[k,w]of Object.entries(N))pin("component."+k,w.raw,w.pin);
 pin("old.source",os,O.SOURCE.pin);ck("source.inverse.before",iv.full_before_utf8,os);ck("source.inverse.after",iv.full_after_utf8,ns);
 let fw=os; for(const r of iv.regions){ck("inverse.before.region",fw.slice(r.after_start_utf16,r.after_start_utf16+r.before.length),r.before);fw=fw.slice(0,r.after_start_utf16)+r.after+fw.slice(r.after_start_utf16+r.before.length);}ck("source.inverse.forward",fw,ns);
 let bw=ns;for(const r of [...iv.regions].reverse()){ck("inverse.after.region",bw.slice(r.after_start_utf16,r.after_start_utf16+r.after.length),r.after);bw=bw.slice(0,r.after_start_utf16)+r.before+bw.slice(r.after_start_utf16+r.after.length);}ck("source.inverse.backward",bw,os);
 ck("source.region.count",iv.regions.length,2);
 ck("driver.literal",N.DRIVER.raw,O.DRIVER.raw);ck("driver.identity",N.DRIVER.pin,O.DRIVER.pin);
 ck("declaration.count",nd.declarations.length,od.declarations.length);
 for(const d of nd.declarations){const b=od.declarations.find(x=>x.name===d.name);ck("header."+d.name,d.full_header,b.full_header);ck("declaration.extent."+d.name,ns.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);pin("declaration.identity."+d.name,d.full_declaration,d.declaration_identity);pin("header.identity."+d.name,d.full_header,d.header_identity);ck("declaration.source."+d.name,d.source,N.SOURCE.pin);ck("declaration.startbyte."+d.name,H.textPin(ns.slice(0,d.source_start_utf16)).bytes,d.source_start_byte);ck("declaration.endbyte."+d.name,H.textPin(ns.slice(0,d.source_end_utf16)).bytes,d.source_end_byte);if(!I.changed.includes(d.name))ck("other.body."+d.name,d.full_declaration,b.full_declaration);}
 for(const t of nt.types){const b=ot.types.find(x=>x.name===t.name);ck("type.source."+t.name,t.source,N.SOURCE.pin);ck("type.header."+t.name,t.complete_source_type,b.complete_source_type);ck("type.expression."+t.name,t.complete_imported_type,b.complete_imported_type);ck("type.example."+t.name,t.complete_imported_example,b.complete_imported_example);ck("type.driver."+t.name,N.DRIVER.raw.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);}
 ck("audits.names",nt.ordered_axiom_audits,ot.ordered_axiom_audits);
 ck("audits.source",[...ns.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),nt.ordered_axiom_audits);
 ck("audits.driver",[...N.DRIVER.raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),nt.ordered_axiom_audits);
 const oldSDK=JSON.parse(O.SDK.raw),newSDK=JSON.parse(N.SDK.raw);
 ck("SDK.all.literal",newSDK,oldSDK);
 ck("SDK.contract.count",newSDK.contracts.length,46);
 ck("SDK.pow_succ.complete",newSDK.contracts.find(x=>x.qualified_name==="Int.pow_succ").full_header,"protected theorem pow_succ (b : Int) (e : Nat) : b ^ (e+1) = (b ^ e) * b");
 ck("SDK.wholes.retained",newSDK.whole_sources,oldSDK.whole_sources);
 for(const x of newSDK.contracts){const w=newSDK.whole_sources.find(y=>y.module===x.module);pin("SDK.whole."+x.qualified_name,w.full_source_utf8,x.source);ck("SDK.extent."+x.qualified_name,w.full_source_utf8.slice(x.source_start_utf16,x.source_end_utf16),x.full_declaration);pin("SDK.header."+x.qualified_name,x.full_header,x.header_identity);pin("SDK.declaration."+x.qualified_name,x.full_declaration,x.declaration_identity);}

 const cl=JSON.parse(N.CLOSURE.raw);
 for(const n of cl.nodes){pin("closure.whole."+n.module,n.full_source_utf8,n.source);if(n.module===I.module){ck("closure.own",n.source,N.SOURCE.pin);ck("closure.own.object",n.object,null);}else if(n.qualification){const i=P.findIndex(x=>x.module===n.module);ck("closure.authority."+n.module,n.qualification.authority,I.authority.pin);ck("closure.path."+n.module,n.qualification.path,["providers",i]);ck("closure.row."+n.module,n.qualification.complete_original_scope,P[i]);ck("closure.source."+n.module,n.source,P[i].source);ck("closure.object."+n.module,n.object,P[i].object);}else{ck("closure.pending.module",n.module,I.pending?.module);ck("closure.pending.source",n.source,I.pending?.source);ck("closure.pending.object",n.object,null);}}
 const con=JSON.parse(N.CONTRACTS.raw),oc=JSON.parse(O.CONTRACTS.raw);
 for(const x of con.contracts){const b=oc.contracts.find(y=>y.qualified_name===x.qualified_name),w=con.whole_sources.find(y=>y.module===x.module);ck("contract.header."+x.qualified_name,x.full_header,b.full_header);ck("contract.body."+x.qualified_name,x.full_declaration,b.full_declaration);ck("contract.extent."+x.qualified_name,w.full_source_utf8.slice(x.source_start_utf16,x.source_end_utf16),x.full_declaration);pin("contract.whole."+x.qualified_name,w.full_source_utf8,x.source);if(x.current_qualification?.authority){const i=P.findIndex(y=>y.module===x.module);ck("contract.row."+x.qualified_name,x.current_qualification.complete_original_scope,P[i]);ck("contract.path."+x.qualified_name,x.current_qualification.path,["providers",i]);}else if(x.module===I.pending?.module)ck("contract.pending."+x.qualified_name,x.source,I.pending.source);}
 const q=JSON.parse(N.QUALIFICATION.raw);
 for(const x of q.qualified_parent_rows){const i=P.findIndex(y=>y.module===x.module);ck("qualification.row."+x.module,x.complete_original_scope,P[i]);ck("qualification.path."+x.module,x.path,["providers",i]);}
 const reuse=JSON.parse(N.REUSE.raw);
 for(const x of reuse.rows){const d=nd.declarations.find(y=>y.name===x.name);ck("reuse.literal."+x.name,x.current_extent.full_declaration,x.donor_extent.full_declaration);ck("reuse.own."+x.name,d.full_declaration,x.current_extent.full_declaration);ck("reuse.source."+x.name,x.subject_source,N.SOURCE.pin);const i=P.findIndex(y=>y.module===x.donor_module);ck("reuse.donor."+x.name,x.current_donor_qualification.complete_original_scope,P[i]);}
 const sp=JSON.parse(N.SOURCE_PACKET.raw);ck("packet.source",sp.source,N.SOURCE.pin);ck("packet.text",sp.full_source_utf8,ns);
 return{schema:"P196_LONGCAP_NATIVE29_TWO_REGION_REPAIR_CHECKS_V1",comparisons:R.length,failures:F.length,checks:R,findings:F,scope:"Pure static delta/source/header/type/owner/reuse joins. No Lean/source/native execution."};
}
