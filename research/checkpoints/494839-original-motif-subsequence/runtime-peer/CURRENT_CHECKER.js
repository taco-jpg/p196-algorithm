function reviewSublistCurrent(I,H){
const Q=[],eq=(a,b)=>H.equal(a,b),ck=(name,pass)=>Q.push({name,pass:!!pass}),D={};
for(const[k,r]of Object.entries(I)){ck("whole bytes "+k,eq(H.textPin(r.raw),r.pin));if(!["source","driver","historical_source"].includes(k))D[k]=JSON.parse(r.raw);}
const A=D.api,S=I.source.raw,V=I.driver.raw,ds=D.declarations.declarations,T=D.types,C=D.contracts,G=D.closure,O=D.historical_api,OD=D.historical_declarations.declarations,OT=D.historical_types,OC=D.historical_contracts,OG=D.historical_closure;
ck("exact subject",A.subject.module==="P196.OriginalMotifSubsequence"&&eq(A.subject.source,I.source.pin)&&eq(A.subject.driver,I.driver.pin));
ck("declaration locator",eq(A.complete_declarations.document,I.declarations.pin)&&eq(A.complete_declarations.path,["declarations"]));
ck("four types locator",eq(A.full_type_packet,I.types.pin)&&eq(A.public_types,T.types)&&T.types.length===4&&T.full_driver_utf8===V);
ck("contracts locator",eq(A.used_defining_contracts.document,I.contracts.pin)&&eq(A.used_defining_contracts.path,["contracts"]));
ck("closure locator",eq(A.dependency_closure,I.closure.pin));
ck("5 declarations/1 private",ds.length===5&&ds.filter(x=>x.private).length===1);
for(const d of ds){const o=OD.find(x=>x.qualified_name===d.qualified_name);ck("literal body "+d.name,!!o&&d.full_declaration===o.full_declaration&&d.full_header===o.full_header);ck("current declaration extent "+d.name,eq(d.source,I.source.pin)&&S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration&&eq(H.textPin(d.full_declaration),d.declaration_identity)&&eq(H.textPin(d.full_header),d.header_identity));}
for(const t of T.types){const o=OT.types.find(x=>x.qualified_name===t.qualified_name),d=ds.find(x=>x.qualified_name===t.qualified_name);ck("literal complete public type "+t.name,!!o&&t.complete_header===o.complete_header&&t.complete_type===o.complete_type&&t.full_example===o.full_example);ck("current type source "+t.name,!!d&&!d.private&&eq(t.source,I.source.pin)&&t.source_start_utf16===d.source_start_utf16&&t.source_end_utf16===d.source_end_utf16&&t.complete_header===d.full_header);ck("exact complete driver "+t.name,eq(t.driver,I.driver.pin)&&V.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_example&&t.full_example==="example : "+t.complete_type+" :=\n  "+t.qualified_name&&eq(H.textPin(t.full_example),t.example_identity));}
const audits=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);ck("ordered two audits",A.ordered_axiom_audits.length===2&&eq(A.ordered_axiom_audits,T.ordered_audits)&&eq(audits(S),T.ordered_audits)&&eq(audits(V),T.ordered_audits));
ck("ten supplier contracts literal",C.contracts.length===10&&eq(C.contracts,OC.contracts));ck("seven whole suppliers literal",C.suppliers.length===7&&eq(C.suppliers,OC.suppliers));
ck("own contract source",eq(C.own_source,I.source.pin));
ck("two pending parents literal",eq(A.parents,O.parents)&&A.parents.length===2);
for(const [n,r]of [["motif",D.motif_peer],["insertion",D.insertion_peer]]){const x=A.parents.find(x=>x.module===r.subject.module);ck("closed parent "+n,!!x&&eq(x.API,r.subject.API)&&eq(x.peer,I[n+"_peer"].pin)&&r.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING"&&r.findings.length===0);}
ck("15 modules/17 edges",G.modules.length===15&&G.edges.length===17&&eq(G.edges,OG.edges)&&eq(G.topological_order,OG.topological_order));
const ps=D.current106.providers;
for(const x of G.modules){const old=OG.modules.find(y=>y.module===x.module);ck("whole closure text "+x.module,eq(H.textPin(x.full_source_utf8),x.source));if(x.module===A.subject.module){ck("fresh own closure",eq(x.source,I.source.pin)&&x.full_source_utf8===S&&x.native_claim===false);}else{ck("inherited closure source "+x.module,!!old&&eq(x.source,old.source)&&x.full_source_utf8===old.full_source_utf8);const p=ps.find(p=>p.module===x.module);if(p)ck("current106 provider "+x.module,eq(x.source,p.source)&&eq(x.object,p.object));else ck("only peer-closed pending parents",A.parents.some(p=>p.module===x.module));}}
ck("own not consumed",!D.current1004.excluded_source_ids.includes(I.source.pin.git_blob));
ck("historical API binding",eq(A.historical_pre_entry_API,I.historical_api.pin));
ck("whole source inverse binding",eq(A.pre_entry_source_inverse,I.correction.pin));
ck("official Init chain binding",eq(A.standard_import_qualification,I.sdk_import.pin)&&eq(C.standard_import_qualification,I.sdk_import.pin));
ck("addition binding",eq(A.whole_addition,I.addition.pin));
ck("complete current addition",D.addition.source.before_utf8===""&&D.addition.source.after_utf8===S&&eq(D.addition.source.pin,I.source.pin)&&D.addition.driver.before_utf8===""&&D.addition.driver.after_utf8===V&&eq(D.addition.driver.pin,I.driver.pin));
ck("no explicit SDK allowlist expansion",eq(G.standard_imports,["Std"])&&eq([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.OriginalMotifInsertion"]));
return{schema:"P196_MOTIF_SUBSEQUENCE_CURRENT_API_CHECKS_V1",comparisons:Q.length,findings:Q.filter(x=>!x.pass),checks:Q,source_invocations:0,driver_invocations:0,provider_invocations:0,native_invocations:0,original_endpoints:0};
}