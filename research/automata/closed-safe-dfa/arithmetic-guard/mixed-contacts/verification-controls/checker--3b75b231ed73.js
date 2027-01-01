function checkActualMixedContacts(A,T,H){
const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(n,a,b)=>ck(n,H.equal(a,b));
const pin=p=>p?{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}:null,peq=(n,a,b)=>eq(n,pin(a),pin(b));
const get=(o,p)=>p.reduce((v,k)=>v==null?undefined:v[k],o),S=T.source,D=T.driver;
const C=JSON.parse(T.closure),G=JSON.parse(T.current_graph),nodes=new Map(C.modules.map(x=>[x.module,x]));
const O=JSON.parse(T.owner_overlay),P=JSON.parse(T.actual58),ownerByModule=new Map(O.owner_repairs.map(x=>[x.module,x])),providerByModule=new Map(P.providers.map(x=>[x.module,x]));
const pub=A.own_declarations.filter(x=>x.visibility==="public");
peq("source",H.textPin(S),A.subject.source);peq("driver",H.textPin(D),A.subject.driver);
eq("whole source",A.whole_source_utf8,S);eq("whole driver",A.complete_public_type_driver.whole_utf8,D);
eq("declarations",A.own_declarations.length,6);eq("public types",pub.length,2);
eq("public order",pub.map(x=>x.qualified_name),A.public_type_order);eq("audit order",A.ordered_audits,A.public_type_order);
eq("source audits",[...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),pub.map(x=>x.name));
eq("driver audits",[...D.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),A.ordered_audits);
ck("no unsupported or missing proof",!/\b(sorry|admit|by_contra|native_decide)\b/.test(S));
for(const [i,d]of A.own_declarations.entries()){
const n="declaration "+i;peq(n+" source",d.source,A.subject.source);
eq(n+" body",S.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
eq(n+" header",S.slice(d.source_header_start_utf16,d.source_header_end_utf16),d.full_header);
peq(n+" header digest",H.textPin(d.full_header),d.header_identity);
peq(n+" body digest",H.textPin(d.full_declaration),d.declaration_identity);
}
for(const [i,u]of A.public_types.entries()){
const d=get(A,u.api_declaration_locator),n="type "+i;
eq(n+" header",u.full_header,d.full_header);eq(n+" type",u.full_type,d.full_type);
eq(n+" arguments",u.explicit_arguments,d.explicit_arguments);
eq(n+" example",D.slice(u.driver_start_utf16,u.driver_end_utf16),u.full_imported_example);
eq(n+" application",u.full_imported_example,"example"+d.full_header.slice(d.full_header.indexOf("\n"))+" := by\n  exact "+d.qualified_name+"\n    "+d.explicit_arguments.join(" "));
peq(n+" digest",H.textPin(u.full_imported_example),u.example_identity);
peq(n+" owner",u.source,A.subject.source);peq(n+" driver",u.driver,A.subject.driver);
}
for(const[k,p]of [["declarations",A.declaration_document],["types",A.public_type_document],["closure",A.complete_source_closure.reference],["addition",A.whole_addition_inverse]])peq(k+" document",H.textPin(T[k]),p);
const embedded={...A.complete_source_closure};delete embedded.reference;eq("embedded closure",embedded,C);

eq("closure size",C.modules.length,74);eq("unique modules",new Set(C.modules.map(x=>x.module)).size,74);
eq("topological set",[...C.topological_order].sort(),C.modules.map(x=>x.module).sort());
const pos=new Map(C.topological_order.map((m,i)=>[m,i]));
for(const r of C.modules){
ck(r.module+" imports",r.imports.every(m=>!m.startsWith("P196.")||nodes.has(m)));
ck(r.module+" dependency order",r.imports.every(m=>!nodes.has(m)||pos.get(m)<pos.get(r.module)));
const g=G.modules.find(x=>x.module===r.module),o=ownerByModule.get(r.module),p=providerByModule.get(r.module);if(g){
peq(r.module+" source",r.source,o?o.current_source:g.source);peq(r.module+" object",r.object,p?p.object:null);eq(r.module+" imports exact",r.imports,g.imports);}else if(o){peq(r.module+" added current owner",r.source,o.current_source);}}
const seen=new Set(),visit=m=>{if(seen.has(m))return;seen.add(m);for(const i of nodes.get(m).imports)if(nodes.has(i))visit(i);};visit(C.root);eq("reachable",seen.size,74);
const os=C.modules.filter(x=>x.object);eq("objects",os.length,56);eq("object bytes",os.reduce((s,r)=>s+r.object.bytes,0),38295352);
eq("pending parents",C.modules.filter(x=>!x.object&&x.module!==C.root).length,17);
peq("own closure source",nodes.get(C.root).source,A.subject.source);eq("own object",nodes.get(C.root).object,null);
eq("own imports",nodes.get(C.root).imports,[...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]));
const apis={};for(const k of["contact_api","stockcycle_api","growth_api"])apis[H.textPin(T[k]).git_blob]=JSON.parse(T[k]);
eq("contracts",A.direct_defining_contracts.contracts.length,38);
for(const[i,d]of A.direct_defining_contracts.contracts.entries()){
const n="contract "+i,w=T.suppliers[d.source.git_blob];
ck(n+" whole text",typeof w==="string");if(typeof w==="string"){peq(n+" whole source",H.textPin(w),d.source);eq(n+" extent",w.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);}
ck(n+" header prefix",d.full_declaration.startsWith(d.full_header));peq(n+" header hash",H.textPin(d.full_header),d.header_identity);peq(n+" body hash",H.textPin(d.full_declaration),d.declaration_identity);peq(n+" current owner",d.source,nodes.get(d.module)?.source);
const ref=d.inherited_contract_reference;if(ref){const from=get(apis[ref.API.git_blob],ref.path);ck(n+" API locator",!!from);if(from){eq(n+" inherited body",d.current_owner_overlay?d.current_owner_overlay.prior_contract.full_declaration:d.full_declaration,from.full_declaration);eq(n+" inherited header",d.full_header,from.full_header);}}}
eq("whole suppliers",A.whole_supplier_sources.length,20);
for(const r of A.whole_supplier_sources)peq("supplier "+r.module,H.textPin(T.suppliers[r.source.git_blob]),r.source);
for(const[i,k]of["contact","stockcycle","growth"].entries()){
const b=A.current_parent_bindings[i],api=JSON.parse(T[k+"_api"]),p=JSON.parse(T[k+"_peer"]);
peq(k+" API",H.textPin(T[k+"_api"]),b.API);peq(k+" peer",H.textPin(T[k+"_peer"]),b.distinct_peer);
peq(k+" API source",api.subject.source,b.historical_source||b.source);peq(k+" API driver",api.subject.driver,b.driver);
peq(k+" peer source",p.subject.source,b.historical_source||b.source);peq(k+" peer driver",p.subject.driver,b.driver);peq(k+" peer API",p.subject.API||p.api,b.API);ck(k+" closed peer",p.status.startsWith("CLOSED"));
}

const contact=JSON.parse(T.contact_api);
for(const cp of A.literal_private_adapter_copies){
eq(cp.name+" local",S.slice(...cp.local_span),cp.full_declaration);
eq(cp.name+" donor",get(contact,cp.donor_locator).full_declaration,cp.full_declaration);
ck(cp.name+" legacy",T.legacy_source.includes(cp.full_declaration));peq(cp.name+" digest",H.textPin(cp.full_declaration),cp.local_declaration_identity);}
eq("literal adapters",A.literal_private_adapter_copies.length,2);
const rank=A.own_declarations.find(x=>x.name==="periodic_marked_rank_eq").full_declaration;
ck("phase rank supplier",rank.includes("periodic_phase_rank c p (j%p) hReturn"));
ck("full return phase",rank.includes("profile_cycle_phase c p hReturn"));
eq("marked rank conversions",(rank.match(/rank_ofFn /g)||[]).length,2);
ck("no greatest or low-switch",pub.every(x=>!/\b(GreatestActual|hLow|B)\b/.test(x.full_header)));
ck("strict prefix",pub[0].full_header.includes("(hBefore : ∀ r, r<t →"));
ck("terminal reserve1",pub[0].full_header.includes("c) 1 (n+t)"));
ck("fixed g before H T",pub[1].full_header.indexOf("∃ g : Nat")<pub[1].full_header.indexOf("∀ H T : Nat"));
ck("g selected before requests",pub[1].full_declaration.indexOf("actual_cycle_has_positive_stock_shift")<pub[1].full_declaration.indexOf("intro H T"));
for(const s of["obtain ⟨n,hn,hWindow⟩","actual_profile_common_windows q L threshold ha c hc p T R","hWindow r hr","c hc p hp hReturn n i0 hNegative hStart"])ck("same-witness "+s,pub[1].full_declaration.includes(s));
for(const s of["i≠g","cycleStockShift c p i<0","((t/p : Nat) : Int)*cycleStockShift c p i","t≤reserveLossHorizon q L c n p i0","iterate profileSuccessor t c=iterate profileSuccessor (t%p) c"])ck("exact conclusion "+s,pub[1].full_header.includes(s));
const addition=JSON.parse(T.addition);eq("new files",addition.files.length,2);
for(const[i,f]of addition.files.entries()){eq("before "+i,f.before,null);eq("before text "+i,f.whole_before,null);eq("after text "+i,f.whole_after,i===0?S:D);peq("after digest "+i,H.textPin(f.whole_after),f.after);}
const context=JSON.parse(T.context);eq("context status",context.status,"CURRENT_AFTER_COMPLETE_ORIGINAL34_PARTITION");eq("context count",context.count,960);ck("fresh source",!context.excluded_source_ids.includes(A.subject.source.git_blob));
peq("context identity",H.textPin(T.context),A.current_authority.current960);peq("current graph identity",H.textPin(T.current_graph),A.current_authority.assembly_prior_graph);
eq("original34 admissions",A.current_authority.source_type_admissions_original34,4);
ck("no execution",Object.values(A.execution).every(x=>x===0));eq("scope",A.selection_scope,"OUTSIDE_FIXED19_GUARD34");

peq("actual58 table",H.textPin(T.actual58),A.current_authority.actual58);
eq("entire actual pool",P.providers.length,58);
eq("entire actual pool bytes",P.providers.reduce((s,p)=>s+p.object.bytes,0),38653904);
peq("owner adjunct",H.textPin(T.owner_overlay),A.current_parent_owner_qualification.reference);
eq("four current owner repairs",O.owner_repairs.length,4);
for(const r of O.owner_repairs){
const raw=T.inverses[r.key],v=JSON.parse(raw),n="owner inverse "+r.key;
peq(n+" whole",H.textPin(raw),r.whole_inverse);peq(n+" prior",v.before,r.prior_source);peq(n+" current",v.after,r.current_source);
let f=v.before_utf8,b=v.after_utf8;
for(const e of v.regions){ck(n+" forward region "+e.label,f.slice(e.start_utf16,e.start_utf16+e.before.length)===e.before);f=f.slice(0,e.start_utf16)+e.after+f.slice(e.start_utf16+e.before.length);}
for(const e of[...v.regions].reverse()){ck(n+" reverse region "+e.label,b.slice(e.start_utf16,e.start_utf16+e.after.length)===e.after);b=b.slice(0,e.start_utf16)+e.before+b.slice(e.start_utf16+e.after.length);}
eq(n+" forward bytes",f,v.after_utf8);eq(n+" reverse bytes",b,v.before_utf8);
peq(n+" prior text hash",H.textPin(v.before_utf8),r.prior_source);peq(n+" current text hash",H.textPin(v.after_utf8),r.current_source);
peq(n+" current closure owner",nodes.get(r.module).source,r.current_source);eq(n+" pending native object",nodes.get(r.module).object,null);
}
ck("all current pending sources fresh",C.modules.filter(r=>!r.object).every(r=>!context.excluded_source_ids.includes(r.source.git_blob)));
return{schema:"P196_ACTUAL_MIXED_CONTACTS_AUTHOR_CHECKS_V1",subject:A.subject,comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,scope:"Pure literal text, complete-type and source-owner checks; no Lean execution.",execution:A.execution};}
